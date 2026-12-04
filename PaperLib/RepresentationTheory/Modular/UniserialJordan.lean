module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.Algebra.Category.ModuleCat.Indecomposable

import TauCeti.Algebra.MonoidAlgebra.Cyclic
import TauCeti.RingTheory.Polynomial.Truncated.Module

/-!
# Truncated Polynomial Algebras, Uniserial Modules, and Unipotent Jordan Blocks

This module develops the modular representation theory of finite cyclic $p$-groups and the
Krull--Schmidt classification of modules over truncated polynomial algebras $A_N = k[X]/(X^N)$:

1. **Modular cyclic prime-power group algebras and unipotent Jordan blocks**:
   unique modular group-algebra isomorphism $k[G] \simeq_k k[X]/(X^{p^n})$ sending
   $g \mapsto 1 + \bar{X}$ (and $g - 1 \mapsto \bar{X}$) for finite cyclic groups of order $p^n$ in
   prime characteristic $p$, together with unipotent Jordan blocks $J_r(1) \in \mathrm{GL}_r(k)$
   and their exact prime-power order $p^n$ when $p^{n-1} < r \le p^n$.
2. **Uniserial modules over $k[X]/(X^N)$**:
   for $0 \le r \le N$ over a field $k$, the $A_N$-submodules of
   $U_{N, r} = A_N / (\bar{X}^r)$ form the finite chain $W_j = \bar{X}^j U_{N, r}$ of dimension
   $r - j$, giving an order isomorphism $\{0, \dots, r\} \simeq_{\mathrm{ord}}
   \mathrm{Sub}_{A_N}(U_{N, r})$, uniseriality, indecomposability for $1 \le r \le N$, and
   simplicity if and only if $r = 1$.
3. **Krull--Schmidt decomposition and dimension bijections**:
   every finitely generated $A_N$-module over a field $k$ decomposes into a finite direct sum of
   blocks $U_{N, d_i}$ ($1 \le d_i \le N$), uniquely up to permutation of block sizes, and
   isomorphism classes of finite-dimensional indecomposable $A_N$-modules (and of
   $k[C_{p^n}]$-representations in characteristic $p$) correspond bijectively to
   $\{1, \dots, N\}$ via $\dim_k$.

## Main declarations

- `MonoidAlgebra.cyclicAlgEquivTruncatedPoly`,
  `MonoidAlgebra.existsUnique_algEquiv_truncatedPoly_of_single_one`,
  `MonoidAlgebra.zmodPowAlgEquivTruncatedPoly`.
- `Matrix.superdiagShift`, `Matrix.GeneralLinearGroup.unipotentJordanBlock`,
  `Matrix.GeneralLinearGroup.unipotentJordanBlock_pow_prime_pow_eq_one`,
  `Matrix.GeneralLinearGroup.orderOf_unipotentJordanBlock`.
- `Polynomial.TruncatedPolyAlg`, `Polynomial.truncatedPolyX`,
  `Polynomial.UniserialTruncatedModule`, `Polynomial.uniserialSubmodule`,
  `Polynomial.uniserialSubmoduleOrderIso`,
  `Polynomial.isUniserial_uniserialTruncatedModule`,
  `Polynomial.isIndecomposable_uniserialTruncatedModule`,
  `Polynomial.isSimpleModule_uniserialTruncatedModule_iff`.
- `Polynomial.exists_directSum_uniserialTruncatedModule`,
  `Polynomial.exists_perm_of_directSum_uniserialTruncatedModule`,
  `ModuleCat.indecomposableTruncatedModEquiv`, `Rep.indecomposableCyclicEquiv`.
-/

@[expose] public section

open CategoryTheory DirectSum Polynomial

/-! ### 1. Modular Cyclic Prime-Power Group Algebras and Unipotent Jordan Blocks -/

namespace MonoidAlgebra

section CyclicPrimePowerGroupAlgebra

variable (k : Type*) {G : Type*} (p n : ℕ) [CommRing k] [CharP k p] [Fact p.Prime] [Group G]

/-- Canonical $k$-algebra isomorphism $k[G] \simeq_k k[X]/(X^{p^n})$ for a finite cyclic group $G$
of order $p^n$ with generator $g$ over a commutative ring $k$ of prime characteristic $p$, sending
$g \mapsto 1 + \bar{X}$ and $g - 1 \mapsto \bar{X}$. -/
noncomputable def cyclicAlgEquivTruncatedPoly (g : G) (hg : Subgroup.zpowers g = ⊤)
    (hcard : Nat.card G = p ^ n) :
    MonoidAlgebra k G ≃ₐ[k] AdjoinRoot ((X : k[X]) ^ (p ^ n)) :=
  let _ : Finite G :=
    Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero n (Fact.out : p.Prime).ne_zero)
  have hker : RingHom.ker (aeval (MonoidAlgebra.of k G g - 1) : k[X] →ₐ[k] MonoidAlgebra k G) =
      Ideal.span {(X : k[X]) ^ (p ^ n)} := by
    rw [TauCeti.MonoidAlgebra.ker_aeval_of_sub_one (fun x ↦ hg ▸ Subgroup.mem_top x), hcard,
      add_pow_char_pow, one_pow, add_sub_cancel_left]
  have hsurj : Function.Surjective
      (aeval (MonoidAlgebra.of k G g - 1) : k[X] →ₐ[k] MonoidAlgebra k G) := by
    exact TauCeti.MonoidAlgebra.aeval_of_sub_one_surjective fun x ↦ hg ▸ Subgroup.mem_top x
  ((Ideal.quotientEquivAlgOfEq k hker).symm.trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)).symm

@[simp, grind =]
theorem cyclicAlgEquivTruncatedPoly_symm_mk (g : G) (hg : Subgroup.zpowers g = ⊤)
    (hcard : Nat.card G = p ^ n) (f : k[X]) :
    (cyclicAlgEquivTruncatedPoly k p n g hg hcard).symm (AdjoinRoot.mk ((X : k[X]) ^ (p ^ n)) f) =
      aeval (MonoidAlgebra.of k G g - 1) f := rfl

@[simp, grind =]
theorem cyclicAlgEquivTruncatedPoly_single_one (g : G) (hg : Subgroup.zpowers g = ⊤)
    (hcard : Nat.card G = p ^ n) :
    cyclicAlgEquivTruncatedPoly k p n g hg hcard (MonoidAlgebra.single g 1) =
      1 + AdjoinRoot.root ((X : k[X]) ^ (p ^ n)) := by
  apply (cyclicAlgEquivTruncatedPoly k p n g hg hcard).symm.injective
  rw [AlgEquiv.symm_apply_apply, ← AdjoinRoot.mk_X, ← map_one (AdjoinRoot.mk _), ← map_add,
    cyclicAlgEquivTruncatedPoly_symm_mk, map_add, map_one, aeval_X, MonoidAlgebra.of_apply,
    add_sub_cancel]

/-- `cyclicAlgEquivTruncatedPoly` sends $g - 1$ to the nilpotent generator $\bar{X}$. -/
theorem cyclicAlgEquivTruncatedPoly_single_one_sub_one (g : G) (hg : Subgroup.zpowers g = ⊤)
    (hcard : Nat.card G = p ^ n) :
    cyclicAlgEquivTruncatedPoly k p n g hg hcard (MonoidAlgebra.single g 1 - 1) =
      AdjoinRoot.root ((X : k[X]) ^ (p ^ n)) := by
  rw [map_sub, map_one, cyclicAlgEquivTruncatedPoly_single_one, add_sub_cancel_left]

/-- For a cyclic group $G = \langle g \rangle$ of order $p^n$ in characteristic $p$, there exists a
unique $k$-algebra isomorphism $k[G] \simeq_k k[X]/(X^{p^n})$ sending $g$ to $1 + \bar{X}$. -/
theorem existsUnique_algEquiv_truncatedPoly_of_single_one (g : G)
    (hg : Subgroup.zpowers g = ⊤) (hcard : Nat.card G = p ^ n) :
    ∃! e : MonoidAlgebra k G ≃ₐ[k] AdjoinRoot ((X : k[X]) ^ (p ^ n)),
      e (MonoidAlgebra.single g 1) = 1 + AdjoinRoot.root ((X : k[X]) ^ (p ^ n)) := by
  refine ⟨cyclicAlgEquivTruncatedPoly k p n g hg hcard,
    cyclicAlgEquivTruncatedPoly_single_one k p n g hg hcard, fun e he ↦ ?_⟩
  apply AlgEquiv.coe_toAlgHom_injective
  refine (MonoidAlgebra.lift k _ G).symm.injective ?_
  refine MonoidHom.eq_of_eqOn_dense (s := {g}) (Subgroup.zpowers_eq_closure g ▸ hg) ?_
  rw [Set.eqOn_singleton]
  exact he.trans (cyclicAlgEquivTruncatedPoly_single_one k p n g hg hcard).symm

/-- Canonical $k$-algebra isomorphism $k[\mathbb{Z}/p^n\mathbb{Z}] \simeq_k k[X]/(X^{p^n})$ in
prime characteristic $p$. -/
noncomputable def zmodPowAlgEquivTruncatedPoly :
    MonoidAlgebra k (Multiplicative (ZMod (p ^ n))) ≃ₐ[k] AdjoinRoot ((X : k[X]) ^ (p ^ n)) :=
  cyclicAlgEquivTruncatedPoly k p n (Multiplicative.ofAdd (1 : ZMod (p ^ n)))
    (by
      have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
      exact eq_top_iff.mpr fun x _ ↦ Subgroup.mem_zpowers_iff.mpr ⟨(Multiplicative.toAdd x).val, by
        rw [zpow_natCast, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]⟩)
    (by
      have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])

@[simp, grind =]
theorem zmodPowAlgEquivTruncatedPoly_symm_root :
    (zmodPowAlgEquivTruncatedPoly k p n).symm (AdjoinRoot.root ((X : k[X]) ^ (p ^ n))) =
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod (p ^ n))) 1 - 1 := by
  rw [zmodPowAlgEquivTruncatedPoly, ← AdjoinRoot.mk_X, cyclicAlgEquivTruncatedPoly_symm_mk,
    aeval_X, MonoidAlgebra.of_apply]

end CyclicPrimePowerGroupAlgebra

end MonoidAlgebra

namespace Matrix

/-- The $r \times r$ superdiagonal nilpotent shift matrix $N_r$ with entries $(N_r)_{i,j} = 1$
when $i + 1 = j$ and $0$ otherwise. -/
def superdiagShift (k : Type*) [Zero k] [One k] (r : ℕ) : Matrix (Fin r) (Fin r) k :=
  Matrix.of fun i j ↦ if i.1 + 1 = j.1 then 1 else 0

@[simp, grind =]
theorem superdiagShift_apply (k : Type*) [Zero k] [One k] (r : ℕ) (i j : Fin r) :
    superdiagShift k r i j = if i.1 + 1 = j.1 then 1 else 0 := rfl

/-- Entrywise formula for the $m$-th power of `Matrix.superdiagShift`. -/
theorem superdiagShift_pow_apply (k : Type*) [Semiring k] (r m : ℕ) (i j : Fin r) :
    (superdiagShift k r ^ m) i j = if i.1 + m = j.1 then 1 else 0 := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · have hne : i.1 ≠ j.1 := fun hv ↦ h (Fin.ext hv); simp [h, hne]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, superdiagShift_apply]
    by_cases hij : i.1 + (m + 1) = j.1
    · let mid : Fin r := ⟨i.1 + m, by omega⟩
      rw [Finset.sum_eq_single mid]
      · have h1 : i.1 + m = mid.1 := rfl
        have h2 : mid.1 + 1 = j.1 := by dsimp [mid]; omega
        simp [h1, h2, hij]
      · intro b _ hb; have hne : i.1 + m ≠ b.1 := fun h ↦ hb (Fin.ext h.symm); simp [hne]
      · exact fun hnot ↦ absurd (Finset.mem_univ mid) hnot
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases h1 : i.1 + m = b.1
      · simp [h1, show b.1 + 1 ≠ j.1 by omega]
      · simp [h1]

/-- For $m \ge r$, `superdiagShift k r ^ m = 0`. -/
theorem superdiagShift_pow_eq_zero_of_le {k : Type*} [Semiring k] {r m : ℕ} (hr : r ≤ m) :
    superdiagShift k r ^ m = 0 := by
  ext i j; rw [superdiagShift_pow_apply, Matrix.zero_apply, ite_eq_right_iff]; omega

/-- Over a nontrivial semiring $k$, `superdiagShift k r ^ m ≠ 0` whenever $m < r$. -/
theorem superdiagShift_pow_ne_zero {k : Type*} [Semiring k] [Nontrivial k] {r m : ℕ}
    (hm : m < r) : superdiagShift k r ^ m ≠ 0 := fun h0 ↦ by
  have hval := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨m, hm⟩
  rw [superdiagShift_pow_apply, Matrix.zero_apply] at hval
  simp at hval

namespace GeneralLinearGroup

/-- The $r \times r$ unipotent Jordan block $J_r(1) = I_r + N_r \in \mathrm{GL}_r(k)$. -/
def unipotentJordanBlock (k : Type*) [Ring k] (r : ℕ) :
    Matrix.GeneralLinearGroup (Fin r) k where
  val := 1 + Matrix.superdiagShift k r
  inv := ∑ m ∈ Finset.range r, (-Matrix.superdiagShift k r) ^ m
  val_inv := by
    have h := mul_neg_geom_sum (-Matrix.superdiagShift k r) r
    rwa [sub_neg_eq_add, neg_pow, Matrix.superdiagShift_pow_eq_zero_of_le (k := k) le_rfl,
      mul_zero, sub_zero] at h
  inv_val := by
    have h := geom_sum_mul_neg (-Matrix.superdiagShift k r) r
    rwa [sub_neg_eq_add, neg_pow, Matrix.superdiagShift_pow_eq_zero_of_le (k := k) le_rfl,
      mul_zero, sub_zero] at h

@[simp, grind =]
theorem val_unipotentJordanBlock (k : Type*) [Ring k] (r : ℕ) :
    (unipotentJordanBlock k r : Matrix (Fin r) (Fin r) k) = 1 + Matrix.superdiagShift k r := rfl

@[simp]
theorem unipotentJordanBlock_zero (k : Type*) [Ring k] : unipotentJordanBlock k 0 = 1 := by
  ext i; exact Fin.elim0 i

@[simp]
theorem unipotentJordanBlock_one (k : Type*) [Ring k] : unipotentJordanBlock k 1 = 1 := by
  ext i j; fin_cases i; fin_cases j; simp

private lemma val_unipotentJordanBlock_pow_prime_pow (k : Type*) (p : ℕ) [CommRing k] [CharP k p]
    [Fact p.Prime] (r m : ℕ) :
    ((unipotentJordanBlock k r ^ (p ^ m) : Matrix.GeneralLinearGroup (Fin r) k) :
      Matrix (Fin r) (Fin r) k) = 1 + Matrix.superdiagShift k r ^ (p ^ m) := by
  have haev := congrArg (Polynomial.aeval (Matrix.superdiagShift k r))
    (by rw [add_pow_char_pow, one_pow] : (1 + X : k[X]) ^ (p ^ m) = 1 + X ^ (p ^ m))
  simpa [Units.val_pow_eq_pow_val] using haev

/-- In prime characteristic $p$, $J_r(1)^{p^n} = I_r$ whenever $r \le p^n$. -/
theorem unipotentJordanBlock_pow_prime_pow_eq_one (k : Type*) (p : ℕ) [CommRing k] [CharP k p]
    [Fact p.Prime] {r n : ℕ} (hr : r ≤ p ^ n) :
    unipotentJordanBlock k r ^ (p ^ n) = 1 := by
  ext i j
  have hmat := val_unipotentJordanBlock_pow_prime_pow k p r n
  rw [Matrix.superdiagShift_pow_eq_zero_of_le hr, add_zero] at hmat
  exact congrFun (congrFun hmat i) j

/-- Over a nontrivial commutative ring $k$ of prime characteristic $p$, if $n \ge 1$ and
$p^{n-1} < r \le p^n$, then the multiplicative order of $J_r(1)$ in $\mathrm{GL}_r(k)$ is $p^n$. -/
theorem orderOf_unipotentJordanBlock (k : Type*) (p : ℕ) [CommRing k] [Nontrivial k] [CharP k p]
    [Fact p.Prime] {r n : ℕ} (hn : 1 ≤ n) (hl : p ^ (n - 1) < r) (hu : r ≤ p ^ n) :
    orderOf (unipotentJordanBlock k r) = p ^ n := by
  obtain ⟨j, _, hj_eq⟩ := (Nat.dvd_prime_pow Fact.out).mp
    (orderOf_dvd_of_pow_eq_one (unipotentJordanBlock_pow_prime_pow_eq_one k p hu))
  by_contra hne
  have hjne : j ≠ n := fun h ↦ hne (h ▸ hj_eq)
  have hpj_lt : p ^ j < r :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)) hl
  have hpow1 : unipotentJordanBlock k r ^ (p ^ j) = 1 := hj_eq ▸ pow_orderOf_eq_one _
  have hmat := val_unipotentJordanBlock_pow_prime_pow k p r j
  rw [hpow1, Units.val_one] at hmat
  exact Matrix.superdiagShift_pow_ne_zero (k := k) hpj_lt
    (by simpa using (congrArg (fun A ↦ A - (1 : Matrix (Fin r) (Fin r) k)) hmat).symm)

end GeneralLinearGroup

end Matrix

/-! ### 2. Uniserial Modules and Krull--Schmidt Classification over $k[X]/(X^N)$ -/

namespace Polynomial

/-- The truncated polynomial $k$-algebra $A_N = k[X]/(X^N)$, realized as `AdjoinRoot (X ^ N)`. -/
abbrev TruncatedPolyAlg (k : Type*) [CommRing k] (N : ℕ) : Type _ :=
  AdjoinRoot ((X : k[X]) ^ N)

/-- The canonical nilpotent residue class $\bar{X} = X \bmod (X^N)$ in `TruncatedPolyAlg k N`. -/
noncomputable def truncatedPolyX (k : Type*) [CommRing k] (N : ℕ) : TruncatedPolyAlg k N :=
  AdjoinRoot.root ((X : k[X]) ^ N)

@[simp, grind =]
theorem truncatedPolyX_pow_self (k : Type*) [CommRing k] (N : ℕ) :
    truncatedPolyX k N ^ N = 0 := by
  rw [truncatedPolyX, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

/-- The cyclic `TruncatedPolyAlg k N`-module $U_{N, r} = A_N / (\bar{X}^r)$. -/
abbrev UniserialTruncatedModule (k : Type*) [CommRing k] (N r : ℕ) : Type _ :=
  TruncatedPolyAlg k N ⧸ Ideal.span {truncatedPolyX k N ^ r}

/-- Canonical quotient ring homomorphism `k[X] →+* UniserialTruncatedModule k N r`. -/
noncomputable def uniserialMk (k : Type*) [CommRing k] (N r : ℕ) :
    k[X] →+* UniserialTruncatedModule k N r :=
  (Ideal.Quotient.mk (Ideal.span {truncatedPolyX k N ^ r})).comp
    (AdjoinRoot.mk ((X : k[X]) ^ N))

@[simp, grind =]
theorem uniserialMk_X_pow_self (k : Type*) [CommRing k] (N r : ℕ) :
    uniserialMk k N r ((X : k[X]) ^ r) = 0 := by
  change Ideal.Quotient.mk _ (AdjoinRoot.mk _ (X ^ r)) = 0
  rw [map_pow, AdjoinRoot.mk_X, ← truncatedPolyX, Ideal.Quotient.mk_singleton_self]

/-- Over a nontrivial commutative ring $k$, `UniserialTruncatedModule k N r` ($r \le N$) has rank
$r$ over $k$. -/
theorem finrank_uniserialTruncatedModule (k : Type*) [CommRing k] [Nontrivial k] {N r : ℕ}
    (hr : r ≤ N) :
    Module.finrank k (UniserialTruncatedModule k N r) = r :=
  AdjoinRoot.finrank_quotient_span_root_X_pow_pow (R := k) hr

/-- Over a commutative ring $k$, `UniserialTruncatedModule k N r` is finitely generated over $k$. -/
theorem finite_uniserialTruncatedModule (k : Type*) [CommRing k] (N r : ℕ) :
    Module.Finite k (UniserialTruncatedModule k N r) :=
  have : Module.Finite k (TruncatedPolyAlg k N) := (monic_X_pow N).finite_adjoinRoot
  Module.Finite.of_surjective
    ((Submodule.mkQ (Ideal.span {truncatedPolyX k N ^ r})).restrictScalars k)
    Ideal.Quotient.mk_surjective

/-- The $j$-th canonical submodule $W_j = \bar{X}^j U_{N, r}$ of
`UniserialTruncatedModule k N r`. -/
noncomputable def uniserialSubmodule (k : Type*) [CommRing k] (N r j : ℕ) :
    Submodule (TruncatedPolyAlg k N) (UniserialTruncatedModule k N r) :=
  Submodule.span (TruncatedPolyAlg k N) {uniserialMk k N r ((X : k[X]) ^ j)}

@[simp]
theorem uniserialSubmodule_zero (k : Type*) [CommRing k] (N r : ℕ) :
    uniserialSubmodule k N r 0 = ⊤ := by
  rw [uniserialSubmodule, pow_zero, map_one]; exact Ideal.Quotient.span_singleton_one _

/-- For $j \ge r$, `uniserialSubmodule k N r j = ⊥`. -/
theorem uniserialSubmodule_of_le (k : Type*) [CommRing k] (N : ℕ) {r j : ℕ} (hrj : r ≤ j) :
    uniserialSubmodule k N r j = ⊥ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrj
  rw [uniserialSubmodule, pow_add, map_mul, uniserialMk_X_pow_self, zero_mul,
    Submodule.span_zero_singleton]

private lemma mem_uniserialSubmodule_iff_dvd (k : Type*) [CommRing k] {N r j : ℕ} (hr : r ≤ N)
    (hj : j ≤ r) (f : k[X]) :
    uniserialMk k N r f ∈ uniserialSubmodule k N r j ↔ (X : k[X]) ^ j ∣ f := by
  refine ⟨fun hmem ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
    have hmul : AdjoinRoot.mk ((X : k[X]) ^ N) g • uniserialMk k N r ((X : k[X]) ^ j) =
        uniserialMk k N r (g * X ^ j) := by simp [uniserialMk, map_mul]; rfl
    rw [hmul, uniserialMk, RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq, ← map_sub,
      Ideal.mem_span_singleton] at ha
    obtain ⟨c, hc⟩ := ha
    obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective c
    rw [truncatedPolyX, ← AdjoinRoot.mk_X, ← map_pow, ← map_mul, AdjoinRoot.mk_eq_mk] at hc
    obtain ⟨q, hq⟩ := hc
    have hfeq : f = g * X ^ j - X ^ r * h - (g * X ^ j - f - X ^ r * h) := by ring
    rw [hfeq, hq]
    exact dvd_sub (dvd_sub (dvd_mul_left _ _) ((pow_dvd_pow X hj).trans (dvd_mul_right _ _)))
      ((pow_dvd_pow X (hj.trans hr)).trans (dvd_mul_right _ _))
  · subst hg
    exact Submodule.mem_span_singleton.mpr ⟨AdjoinRoot.mk _ g, by
      simp [uniserialMk, map_mul, mul_comm]; rfl⟩

private lemma uniserialSubmodule_le_iff (k : Type*) [Field k] {N r j₁ j₂ : ℕ} (hr : r ≤ N)
    (hj₂ : j₂ ≤ r) :
    uniserialSubmodule k N r j₁ ≤ uniserialSubmodule k N r j₂ ↔ j₂ ≤ j₁ :=
  ⟨fun hle ↦ by
    have hdvd := (mem_uniserialSubmodule_iff_dvd k hr hj₂ ((X : k[X]) ^ j₁)).mp
      (hle (Submodule.subset_span rfl))
    simpa only [natDegree_X_pow] using Polynomial.natDegree_le_of_dvd hdvd (monic_X_pow j₁).ne_zero,
   fun hj ↦ by
    rw [uniserialSubmodule, Submodule.span_singleton_le_iff_mem]
    exact (mem_uniserialSubmodule_iff_dvd k hr hj₂ ((X : k[X]) ^ j₁)).mpr (pow_dvd_pow X hj)⟩

/-- Over a field $k$ and $r \le N$, every $A_N$-submodule of $U_{N, r}$ equals $W_j$ for a unique
$j \le r$. -/
theorem eq_uniserialSubmodule_of_submodule (k : Type*) [Field k] {N r : ℕ} (hr : r ≤ N)
    (S : Submodule (TruncatedPolyAlg k N) (UniserialTruncatedModule k N r)) :
    ∃! j : ℕ, j ≤ r ∧ S = uniserialSubmodule k N r j := by
  let J : Ideal k[X] :=
    { carrier := uniserialMk k N r ⁻¹' (S : Set (UniserialTruncatedModule k N r))
      add_mem' := fun ha hb ↦ by rw [Set.mem_preimage, map_add]; exact S.add_mem ha hb
      zero_mem' := by rw [Set.mem_preimage, map_zero]; exact S.zero_mem
      smul_mem' := fun c {a} ha ↦ by
        rw [Set.mem_preimage, smul_eq_mul]
        have hsm : uniserialMk k N r (c * a) =
            AdjoinRoot.mk ((X : k[X]) ^ N) c • uniserialMk k N r a := by
          simp [uniserialMk, map_mul]; rfl
        exact hsm ▸ S.smul_mem _ ha }
  have hXr : (X : k[X]) ^ r ∈ J := by
    change uniserialMk k N r ((X : k[X]) ^ r) ∈ S; rw [uniserialMk_X_pow_self]; exact S.zero_mem
  have hgJ : J = Ideal.span {Submodule.IsPrincipal.generator J} :=
    (Submodule.IsPrincipal.span_singleton_generator J).symm
  obtain ⟨j, hjr, hassoc⟩ :=
    (dvd_prime_pow Polynomial.prime_X r).mp (Ideal.mem_span_singleton.mp (hgJ ▸ hXr))
  have hJspan : J = Ideal.span {(X : k[X]) ^ j} := by
    rw [hgJ, Ideal.span_singleton_eq_span_singleton.mpr hassoc]
  have hS : S = uniserialSubmodule k N r j := by
    ext u
    obtain ⟨f, rfl⟩ := (Ideal.Quotient.mk_surjective.comp AdjoinRoot.mk_surjective) u
    exact (Iff.rfl : f ∈ J ↔ _).trans
      ((hJspan ▸ Ideal.mem_span_singleton).trans (mem_uniserialSubmodule_iff_dvd k hr hjr f).symm)
  exact ⟨j, ⟨hjr, hS⟩, fun j' ⟨hj'r, hS'⟩ ↦ le_antisymm
    ((uniserialSubmodule_le_iff k hr hj'r).mp (by rw [← hS, ← hS']))
    ((uniserialSubmodule_le_iff k hr hjr).mp (by rw [← hS, ← hS']))⟩

/-- Over a field $k$, the $j$-th submodule $W_j = \bar{X}^j U_{N, r}$ ($j \le r \le N$) has
$k$-dimension $r - j$. -/
theorem finrank_uniserialSubmodule (k : Type*) [Field k] {N r j : ℕ} (hr : r ≤ N) (hjr : j ≤ r) :
    Module.finrank k (uniserialSubmodule k N r j) = r - j := by
  set I : Ideal (TruncatedPolyAlg k N) := Ideal.span {truncatedPolyX k N ^ r}
  set J : Ideal (TruncatedPolyAlg k N) := Ideal.span {truncatedPolyX k N ^ j}
  have hsub : uniserialSubmodule k N r j = Submodule.map I.mkQ J := by
    rw [uniserialSubmodule, Submodule.map_span, Set.image_singleton, uniserialMk,
      RingHom.comp_apply, map_pow, AdjoinRoot.mk_X]; rfl
  rw [hsub]
  have : Module.Finite k (TruncatedPolyAlg k N) := (monic_X_pow N).finite_adjoinRoot
  have : Module.Finite k (TruncatedPolyAlg k N ⧸ I) :=
    Module.Finite.of_surjective (I.mkQ.restrictScalars k) Ideal.Quotient.mk_surjective
  have hadd := Submodule.finrank_quotient_add_finrank ((Submodule.map I.mkQ J).restrictScalars k)
  have hsup : I ⊔ J = Ideal.span {truncatedPolyX k N ^ j} :=
    le_antisymm (sup_le (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hjr)) le_rfl)
      le_sup_right
  have hq : Module.finrank k ((TruncatedPolyAlg k N ⧸ I) ⧸
      (Submodule.map I.mkQ J).restrictScalars k) = j := by
    rw [(Submodule.Quotient.restrictScalarsEquiv k (Submodule.map I.mkQ J)).finrank_eq,
      ((Submodule.quotientQuotientEquivQuotientSup I J).restrictScalars k).finrank_eq, hsup]
    exact finrank_uniserialTruncatedModule k (hjr.trans hr)
  have hrs : Module.finrank k ((Submodule.map I.mkQ J).restrictScalars k) =
      Module.finrank k (Submodule.map I.mkQ J) :=
    ((Submodule.restrictScalarsEquiv k (TruncatedPolyAlg k N) (TruncatedPolyAlg k N ⧸ I)
      (Submodule.map I.mkQ J)).restrictScalars k).finrank_eq
  refine Nat.eq_sub_of_add_eq' ?_
  calc j + Module.finrank k (Submodule.map I.mkQ J)
      = Module.finrank k ((TruncatedPolyAlg k N ⧸ I) ⧸
          (Submodule.map I.mkQ J).restrictScalars k) +
        Module.finrank k ((Submodule.map I.mkQ J).restrictScalars k) := by rw [hq, hrs]
    _ = r := hadd.trans (finrank_uniserialTruncatedModule k hr)

/-- Canonical order isomorphism from `Fin (r + 1)` onto the $A_N$-submodule lattice of $U_{N, r}$
($r \le N$ over a field $k$), sending $i \mapsto W_{r - i}$. -/
noncomputable def uniserialSubmoduleOrderIso (k : Type*) [Field k] {N r : ℕ} (hr : r ≤ N) :
    Fin (r + 1) ≃o Submodule (TruncatedPolyAlg k N) (UniserialTruncatedModule k N r) :=
  have hbij : Function.Bijective (fun i : Fin (r + 1) ↦ uniserialSubmodule k N r (r - i.1)) :=
    ⟨fun i₁ i₂ heq ↦ Fin.ext <| by
      have h1 := (uniserialSubmodule_le_iff k hr (Nat.sub_le r _)).mp heq.le
      have h2 := (uniserialSubmodule_le_iff k hr (Nat.sub_le r _)).mp heq.ge
      omega,
     fun S ↦ by
      obtain ⟨j, ⟨hjr, rfl⟩, -⟩ := eq_uniserialSubmodule_of_submodule k hr S
      exact ⟨⟨r - j, by omega⟩, by dsimp only; rw [Nat.sub_sub_self hjr]⟩⟩
  { toEquiv := Equiv.ofBijective _ hbij
    map_rel_iff' := fun {i₁ i₂} ↦ by
      rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply,
        uniserialSubmodule_le_iff k hr (Nat.sub_le r _), Fin.le_iff_val_le_val]
      omega }

@[simp, grind =]
theorem uniserialSubmoduleOrderIso_apply (k : Type*) [Field k] {N r : ℕ} (hr : r ≤ N)
    (i : Fin (r + 1)) :
    uniserialSubmoduleOrderIso k hr i = uniserialSubmodule k N r (r - i.1) := rfl

/-- Over a field $k$ and $r \le N$, the $A_N$-submodules of $U_{N, r}$ are totally ordered
(making $U_{N, r}$ uniserial). -/
theorem isUniserial_uniserialTruncatedModule (k : Type*) [Field k] {N r : ℕ} (hr : r ≤ N)
    (A B : Submodule (TruncatedPolyAlg k N) (UniserialTruncatedModule k N r)) :
    A ≤ B ∨ B ≤ A := by
  let e := uniserialSubmoduleOrderIso k hr
  rw [← e.apply_symm_apply A, ← e.apply_symm_apply B, e.map_rel_iff, e.map_rel_iff]
  exact le_total (e.symm A) (e.symm B)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
private noncomputable def uniserialOpEquiv (k : Type*) [CommRing k] (N r : ℕ) :
    UniserialTruncatedModule k N r ≃ₛₗ[(RingEquiv.toOpposite (TruncatedPolyAlg k N) :
      TruncatedPolyAlg k N →+* (TruncatedPolyAlg k N)ᵐᵒᵖ)]
      ((TruncatedPolyAlg k N)ᵐᵒᵖ ⧸ Ideal.span {MulOpposite.op (truncatedPolyX k N ^ r)}) :=
  let e := Ideal.quotientEquiv (Ideal.span {truncatedPolyX k N ^ r})
    (Ideal.span {MulOpposite.op (truncatedPolyX k N ^ r)})
    (RingEquiv.toOpposite (TruncatedPolyAlg k N))
    (by simp [Ideal.map_span])
  { e.toAddEquiv with
    map_smul' := fun a x ↦ by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      change e (Ideal.Quotient.mk _ a * Ideal.Quotient.mk _ b) =
        MulOpposite.op a • e (Ideal.Quotient.mk _ b)
      rw [map_mul]
      rfl }

/-- Over a field $k$, $U_{N, r}$ is indecomposable for $1 \le r \le N$. -/
theorem isIndecomposable_uniserialTruncatedModule (k : Type*) [Field k] {N r : ℕ}
    (hr1 : 1 ≤ r) (hr : r ≤ N) :
    TauCeti.IsIndecomposableModule (TruncatedPolyAlg k N) (UniserialTruncatedModule k N r) := by
  have _ := RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite (TruncatedPolyAlg k N))
  have _ := RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite (TruncatedPolyAlg k N))
  exact (TauCeti.isIndecomposableModule_quotient_span_op_root_X_pow_pow (K := k) hr1 hr)
    |>.of_linearEquiv (uniserialOpEquiv k N r).symm

/-- Over a field $k$ and $0 \le r \le N$, $U_{N, r}$ is a simple $A_N$-module iff $r = 1$. -/
theorem isSimpleModule_uniserialTruncatedModule_iff (k : Type*) [Field k] {N r : ℕ}
    (hr : r ≤ N) :
    IsSimpleModule (TruncatedPolyAlg k N) (UniserialTruncatedModule k N r) ↔ r = 1 := by
  let e := uniserialSubmoduleOrderIso k hr
  have he0 : e 0 = ⊥ := by
    rw [uniserialSubmoduleOrderIso_apply, Fin.val_zero, Nat.sub_zero,
      uniserialSubmodule_of_le k N le_rfl]
  have helast : e (Fin.last r) = ⊤ := by
    rw [uniserialSubmoduleOrderIso_apply, Fin.val_last, Nat.sub_self, uniserialSubmodule_zero]
  refine ⟨fun hsimple ↦ ?_, fun hr1 ↦ ?_⟩
  · have : Nontrivial (UniserialTruncatedModule k N r) :=
      IsSimpleModule.nontrivial (TruncatedPolyAlg k N) _
    rcases eq_or_ne r 0 with rfl | hr0
    · exact absurd (helast.symm.trans he0) top_ne_bot
    · by_contra hne
      let mid : Fin (r + 1) := ⟨1, by omega⟩
      refine (hsimple.eq_bot_or_eq_top (e mid)).elim
        (fun hb ↦ Nat.one_ne_zero (congrArg Fin.val (e.injective (hb.trans he0.symm))))
        (fun ht ↦ ?_)
      have hv := congrArg Fin.val (e.injective (ht.trans helast.symm))
      dsimp [mid] at hv; omega
  · subst hr1
    have : Nontrivial (UniserialTruncatedModule k N 1) :=
      (isIndecomposable_uniserialTruncatedModule k le_rfl hr).nontrivial
    exact @IsSimpleModule.mk _ _ _ _ _
      { eq_bot_or_eq_top := fun S ↦ by
          obtain ⟨j, rfl⟩ := e.surjective S
          fin_cases j
          · exact Or.inl he0
          · exact Or.inr helast }

/-- Every finitely generated indecomposable $A_N$-module over a field $k$ is isomorphic to
$U_{N, r}$ for some $1 \le r \le N$. -/
theorem exists_uniserial_of_isIndecomposable (k : Type*) [Field k] {N : ℕ}
    {M : Type*} [AddCommGroup M] [Module (TruncatedPolyAlg k N) M]
    [Module.Finite (TruncatedPolyAlg k N) M]
    (h : TauCeti.IsIndecomposableModule (TruncatedPolyAlg k N) M) :
    ∃ r, 1 ≤ r ∧ r ≤ N ∧ Nonempty (M ≃ₗ[TruncatedPolyAlg k N] UniserialTruncatedModule k N r) := by
  let eOp := RingEquiv.toOpposite (TruncatedPolyAlg k N)
  have _ := RingHomInvPair.of_ringEquiv eOp
  have _ := RingHomInvPair.of_ringEquiv_symm eOp
  let _ : Module (TruncatedPolyAlg k N)ᵐᵒᵖ M := Module.compHom M eOp.symm.toRingHom
  let eId : M ≃ₛₗ[(eOp : TruncatedPolyAlg k N →+* (TruncatedPolyAlg k N)ᵐᵒᵖ)] M :=
    { AddEquiv.refl M with
      map_smul' := fun a m ↦ by change a • m = eOp.symm (eOp a) • m; simp }
  have _ : Module.Finite (TruncatedPolyAlg k N)ᵐᵒᵖ M := by
    obtain ⟨s, hs⟩ := ‹Module.Finite (TruncatedPolyAlg k N) M›.fg_top
    refine ⟨⟨s, ?_⟩⟩
    have hmap := Submodule.map_span eId.toLinearMap (s : Set M)
    rw [hs, Submodule.map_top, LinearMap.range_eq_top.mpr eId.surjective] at hmap
    simpa [eId] using hmap.symm
  obtain ⟨r, hr, hrN, ⟨g⟩⟩ :=
    TauCeti.exists_linearEquiv_quotient_span_op_root_X_pow_pow_of_isIndecomposableModule (K := k)
      (n := N) (h.of_linearEquiv eId)
  exact ⟨r, hr, hrN, ⟨(eId.trans g).trans (uniserialOpEquiv k N r).symm⟩⟩

/-- Over a field $k$, every finitely generated $A_N$-module decomposes as a finite direct sum
$\bigoplus_{i=1}^s U_{N, d_i}$ with $1 \le d_i \le N$. -/
theorem exists_directSum_uniserialTruncatedModule (k : Type*) [Field k] (N : ℕ)
    (M : Type*) [AddCommGroup M] [Module (TruncatedPolyAlg k N) M]
    [Module.Finite (TruncatedPolyAlg k N) M] :
    ∃ (s : ℕ) (d : Fin s → ℕ), (∀ i, 1 ≤ d i ∧ d i ≤ N) ∧
      Nonempty (M ≃ₗ[TruncatedPolyAlg k N] ⨁ i, UniserialTruncatedModule k N (d i)) := by
  have : Module.Finite k (TruncatedPolyAlg k N) := (monic_X_pow N).finite_adjoinRoot
  have : IsArtinianRing (TruncatedPolyAlg k N) := .of_finite k _
  have : IsNoetherianRing (TruncatedPolyAlg k N) := isNoetherian_of_tower k inferInstance
  obtain ⟨S, hS, ⟨f⟩⟩ :=
    TauCeti.exists_linearEquiv_directSum_isIndecomposableModule (A := TruncatedPolyAlg k N) (M := M)
  choose d hd1 hdN g using fun U : S ↦ exists_uniserial_of_isIndecomposable k (hS U U.2)
  exact ⟨_, d ∘ (Fintype.equivFin S).symm, fun i ↦ ⟨hd1 _, hdN _⟩,
    ⟨f ≪≫ₗ DFinsupp.mapRange.linearEquiv (fun U ↦ (g U).some) ≪≫ₗ
      DirectSum.lequivCongrLeft _ (Fintype.equivFin S)⟩⟩

/-- Krull--Schmidt permutation uniqueness for uniserial direct-sum decompositions over
`TruncatedPolyAlg k N`. -/
theorem exists_perm_of_directSum_uniserialTruncatedModule (k : Type*) [Field k] (N : ℕ)
    {s₁ s₂ : ℕ} {d₁ : Fin s₁ → ℕ} {d₂ : Fin s₂ → ℕ}
    (hd₁ : ∀ i, 1 ≤ d₁ i ∧ d₁ i ≤ N) (hd₂ : ∀ j, 1 ≤ d₂ j ∧ d₂ j ≤ N)
    (e : (⨁ i : Fin s₁, UniserialTruncatedModule k N (d₁ i)) ≃ₗ[TruncatedPolyAlg k N]
      (⨁ j : Fin s₂, UniserialTruncatedModule k N (d₂ j))) :
    ∃ σ : Fin s₁ ≃ Fin s₂, ∀ i, d₂ (σ i) = d₁ i := by
  have : Module.Finite k (TruncatedPolyAlg k N) := (monic_X_pow N).finite_adjoinRoot
  have : IsArtinianRing (TruncatedPolyAlg k N) := .of_finite k _
  have : IsNoetherianRing (TruncatedPolyAlg k N) := isNoetherian_of_tower k inferInstance
  have hloc : ∀ i : Fin s₁, IsLocalRing (Module.End (TruncatedPolyAlg k N)
      (UniserialTruncatedModule k N (d₁ i))) := fun i ↦
    TauCeti.isLocalRing_end_of_isIndecomposable
      (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
      (isIndecomposable_uniserialTruncatedModule k (hd₁ i).1 (hd₁ i).2)
  obtain ⟨σ, hσ⟩ := TauCeti.exists_equiv_linearEquiv_of_directSumEquiv e hloc
    (fun j ↦ isIndecomposable_uniserialTruncatedModule k (hd₂ j).1 (hd₂ j).2)
  refine ⟨σ, fun i ↦ ?_⟩
  obtain ⟨ei⟩ := hσ i
  rw [← finrank_uniserialTruncatedModule k (hd₁ i).2,
    ← finrank_uniserialTruncatedModule k (hd₂ (σ i)).2]
  exact (ei.restrictScalars k).symm.finrank_eq

end Polynomial

namespace ModuleCat

section IndecomposableTruncatedIsoClass

universe u v

/-- Predicate that `M : ModuleCat.{v} A` is finite-dimensional over $k$ and indecomposable. -/
def IsFinDimIndecomposable (k : Type v) [Field k] {A : Type u} [Ring A] [Algebra k A]
    (M : ModuleCat.{v} A) : Prop :=
  Module.Finite k (RestrictScalars k A M) ∧ CategoryTheory.Indecomposable M

/-- Isomorphism setoid on finite-dimensional indecomposable `ModuleCat.{v} A` objects. -/
def finDimIndecomposableSetoid (k : Type v) [Field k] (A : Type u) [Ring A] [Algebra k A] :
    Setoid {M : ModuleCat.{v} A // M.IsFinDimIndecomposable k} where
  r M₁ M₂ := Nonempty (M₁.1 ≅ M₂.1)
  iseqv := ⟨fun _ ↦ ⟨Iso.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁ ≪≫ e₂⟩⟩

/-- Isomorphism classes of finite-dimensional indecomposable $A$-modules over $k$. -/
abbrev FinDimIndecomposableIsoClass (k : Type v) [Field k] (A : Type u) [Ring A] [Algebra k A] :
    Type (max u (v + 1)) :=
  Quotient (finDimIndecomposableSetoid k A)

/-- Linear equivalence on $k$-scalar restrictions induced by a `ModuleCat A` isomorphism. -/
noncomputable def restrictScalarsIsoLinearEquiv (k : Type v) [Field k]
    {A : Type u} [Ring A] [Algebra k A] {M₁ M₂ : ModuleCat.{v} A} (e : M₁ ≅ M₂) :
    RestrictScalars k A M₁ ≃ₗ[k] RestrictScalars k A M₂ where
  toFun v := (RestrictScalars.addEquiv k A M₂).symm (e.hom.hom (RestrictScalars.addEquiv k A M₁ v))
  invFun w := (RestrictScalars.addEquiv k A M₁).symm (e.inv.hom (RestrictScalars.addEquiv k A M₂ w))
  left_inv v := by apply (RestrictScalars.addEquiv k A M₁).injective; simp
  right_inv w := by apply (RestrictScalars.addEquiv k A M₂).injective; simp
  map_add' x y := by apply (RestrictScalars.addEquiv k A M₂).injective; simp [map_add]
  map_smul' c x := by
    apply (RestrictScalars.addEquiv k A M₂).injective; simp [RestrictScalars.addEquiv_map_smul]

private def restrictScalarsLinearEquivOfTower (k : Type*) [CommSemiring k] (A : Type*)
    [Semiring A] [Algebra k A] (M : Type*) [AddCommMonoid M] [Module k M] [Module A M]
    [IsScalarTower k A M] : RestrictScalars k A M ≃ₗ[k] M :=
  { RestrictScalars.addEquiv k A M with
    map_smul' := fun c x ↦ by
      change RestrictScalars.addEquiv k A M (c • x) = c • RestrictScalars.addEquiv k A M x
      rw [RestrictScalars.addEquiv_map_smul, IsScalarTower.algebraMap_smul] }

/-- `UniserialTruncatedModule k N r` is finite-dimensional over $k$ in `ModuleCat`. -/
lemma finite_uniserial_restrictScalars (k : Type v) [Field k] (N r : ℕ) :
    Module.Finite k (RestrictScalars k (TruncatedPolyAlg k N)
      (ModuleCat.of (TruncatedPolyAlg k N) (UniserialTruncatedModule k N r))) := by
  have : Module.Finite k (UniserialTruncatedModule k N r) :=
    Polynomial.finite_uniserialTruncatedModule k N r
  exact Module.Finite.equiv (restrictScalarsLinearEquivOfTower k (TruncatedPolyAlg k N) _).symm

/-- `UniserialTruncatedModule k N r` ($1 \le r \le N$) is finite-dimensional and indecomposable in
`ModuleCat (TruncatedPolyAlg k N)`. -/
theorem isFinDimIndecomposable_uniserial (k : Type v) [Field k] {N r : ℕ}
    (hr1 : 1 ≤ r) (hr : r ≤ N) :
    (ModuleCat.of (TruncatedPolyAlg k N)
      (UniserialTruncatedModule k N r)).IsFinDimIndecomposable k :=
  ⟨finite_uniserial_restrictScalars k N r,
   (TauCeti.indecomposable_iff_isIndecomposableModule _).mpr
     (Polynomial.isIndecomposable_uniserialTruncatedModule k hr1 hr)⟩

/-- An $A_N$-linear equivalence with `UniserialTruncatedModule k N r` ($r \le N$) forces
$k$-dimension $r$. -/
lemma finrank_restrictScalars_eq_of_algEquiv {k : Type v} [Field k] {N r : ℕ}
    {M : ModuleCat.{v} (TruncatedPolyAlg k N)} (hr : r ≤ N)
    (eU : M ≃ₗ[TruncatedPolyAlg k N] UniserialTruncatedModule k N r) :
    Module.finrank k (RestrictScalars k (TruncatedPolyAlg k N) M) = r :=
  ((restrictScalarsIsoLinearEquiv k eU.toModuleIso).trans
    (restrictScalarsLinearEquivOfTower k (TruncatedPolyAlg k N) _)).finrank_eq.trans
    (Polynomial.finrank_uniserialTruncatedModule k hr)

/-- Canonical bijection between isomorphism classes of finite-dimensional indecomposable
$A_N$-modules over a field $k$ and $\{r : \mathbb{N} \mid 1 \le r \le N\}$ via $k$-dimension. -/
noncomputable def indecomposableTruncatedModEquiv (k : Type v) [Field k] (N : ℕ) :
    FinDimIndecomposableIsoClass k (TruncatedPolyAlg k N) ≃ {r : ℕ // 1 ≤ r ∧ r ≤ N} where
  toFun := Quotient.lift
    (fun M ↦ ⟨Module.finrank k (RestrictScalars k (TruncatedPolyAlg k N) M.1), by
      have : Module.Finite k (RestrictScalars k (TruncatedPolyAlg k N) M.1) := M.2.1
      let _ : Module (TruncatedPolyAlg k N) (RestrictScalars k (TruncatedPolyAlg k N) M.1) :=
        RestrictScalars.moduleOrig k _ M.1
      have : Module.Finite (TruncatedPolyAlg k N) M.1 :=
        Module.Finite.of_restrictScalars_finite k (TruncatedPolyAlg k N)
          (RestrictScalars k (TruncatedPolyAlg k N) M.1)
      obtain ⟨r, hr1, hrN, ⟨eU⟩⟩ := Polynomial.exists_uniserial_of_isIndecomposable k
        ((TauCeti.indecomposable_iff_isIndecomposableModule M.1).mp M.2.2)
      rw [finrank_restrictScalars_eq_of_algEquiv hrN eU]; exact ⟨hr1, hrN⟩⟩)
    (fun _ _ ⟨e⟩ ↦ Subtype.ext (restrictScalarsIsoLinearEquiv k e).finrank_eq)
  invFun r := ⟦⟨ModuleCat.of (TruncatedPolyAlg k N) (UniserialTruncatedModule k N r.1),
    isFinDimIndecomposable_uniserial k r.2.1 r.2.2⟩⟧
  left_inv := Quotient.ind fun M ↦ by
    have : Module.Finite k (RestrictScalars k (TruncatedPolyAlg k N) M.1) := M.2.1
    let _ : Module (TruncatedPolyAlg k N) (RestrictScalars k (TruncatedPolyAlg k N) M.1) :=
      RestrictScalars.moduleOrig k _ M.1
    have : Module.Finite (TruncatedPolyAlg k N) M.1 :=
      Module.Finite.of_restrictScalars_finite k (TruncatedPolyAlg k N)
        (RestrictScalars k (TruncatedPolyAlg k N) M.1)
    obtain ⟨r, _, hrN, ⟨eU⟩⟩ := Polynomial.exists_uniserial_of_isIndecomposable k
      ((TauCeti.indecomposable_iff_isIndecomposableModule M.1).mp M.2.2)
    have hdim := finrank_restrictScalars_eq_of_algEquiv hrN eU
    exact Quotient.sound ⟨(hdim ▸ eU.symm).toModuleIso⟩
  right_inv r := Subtype.ext (finrank_restrictScalars_eq_of_algEquiv r.2.2 (LinearEquiv.refl _ _))

@[simp, grind =]
theorem val_indecomposableTruncatedModEquiv_mk (k : Type v) [Field k] (N : ℕ)
    (M : {M : ModuleCat.{v} (TruncatedPolyAlg k N) // M.IsFinDimIndecomposable k}) :
    (indecomposableTruncatedModEquiv k N ⟦M⟧).1 =
      Module.finrank k (RestrictScalars k (TruncatedPolyAlg k N) M.1) := rfl

end IndecomposableTruncatedIsoClass

end ModuleCat

namespace Rep

section TruncatedBridgeAndCyclic

universe u v

/-- Predicate that `M : Rep.{v} k G` is finite-dimensional over $k$ and indecomposable. -/
def IsFinDimIndecomposable {k : Type v} [Field k] {G : Type u} [Group G] (M : Rep.{v} k G) :
    Prop :=
  Module.Finite k M ∧ CategoryTheory.Indecomposable M

/-- Isomorphism setoid on finite-dimensional indecomposable `Rep.{v} k G` objects. -/
def finDimIndecomposableSetoid (k : Type v) [Field k] (G : Type u) [Group G] :
    Setoid {M : Rep.{v} k G // M.IsFinDimIndecomposable} where
  r M₁ M₂ := Nonempty (M₁.1 ≅ M₂.1)
  iseqv := ⟨fun _ ↦ ⟨Iso.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁ ≪≫ e₂⟩⟩

/-- Isomorphism classes of finite-dimensional indecomposable $k$-representations of $G$. -/
abbrev FinDimIndecomposableIsoClass (k : Type v) [Field k] (G : Type u) [Group G] :
    Type (max u (v + 1)) :=
  Quotient (finDimIndecomposableSetoid k G)

/-- Direct sum of a `Type`-indexed family in `Rep.{v} k G`. -/
noncomputable def directSum {k : Type v} [Semiring k] {G : Type u} [Monoid G] {ι : Type}
    (P : ι → Rep.{v} k G) : Rep.{v} k G :=
  Rep.of (Representation.directSum fun i ↦ (P i).ρ)

/-- Direct-sum congruence isomorphism in `Rep.{v} k G`. -/
noncomputable def directSumIsoCongr {k : Type v} [Semiring k] {G : Type u} [Monoid G] {ι : Type}
    {P₁ P₂ : ι → Rep.{v} k G} (e : ∀ i, P₁ i ≅ P₂ i) :
    directSum P₁ ≅ directSum P₂ :=
  Rep.mkIso <| .mk
    (DFinsupp.mapRange.linearEquiv fun i ↦ (Representation.equivOfIso (e i)).toLinearEquiv)
    fun g ↦ LinearMap.ext fun f ↦ DFinsupp.ext fun i ↦
      Rep.hom_comm_apply (e i).hom g (f i)

/-- Underlying vector space of `W : Rep.{v} k G` viewed as a `TruncatedPolyAlg k N`-module along
`φ : k[G] ≃ₐ[k] TruncatedPolyAlg k N`. -/
def TruncatedCarrier {k : Type v} {G : Type u} [Field k] [Group G] {N : ℕ}
    (_φ : MonoidAlgebra k G ≃ₐ[k] TruncatedPolyAlg k N) (W : Rep.{v} k G) : Type v :=
  W.V

namespace TruncatedCarrier

variable {k : Type v} {G : Type u} [Field k] [Group G] {N : ℕ}
  (φ : MonoidAlgebra k G ≃ₐ[k] TruncatedPolyAlg k N) (W : Rep.{v} k G)

/-- Underlying additive group structure on `TruncatedCarrier φ W`. -/
instance : AddCommGroup (TruncatedCarrier φ W) := inferInstanceAs (AddCommGroup W.V)

/-- Underlying $k$-vector space structure on `TruncatedCarrier φ W`. -/
instance : Module k (TruncatedCarrier φ W) := inferInstanceAs (Module k W.V)

/-- Finite-dimensionality over $k$ transfers to `TruncatedCarrier φ W`. -/
instance [Module.Finite k W] : Module.Finite k (TruncatedCarrier φ W) :=
  inferInstanceAs (Module.Finite k W)

/-- Induced $A_N$-module structure on `TruncatedCarrier φ W` via $\varphi^{-1}$. -/
noncomputable instance : Module (TruncatedPolyAlg k N) (TruncatedCarrier φ W) :=
  Module.compHom W.V (W.ρ.asAlgebraHom.comp φ.symm).toRingHom

/-- Compatibility of $k$-scalars and $A_N$-scalars on `TruncatedCarrier φ W`. -/
instance : IsScalarTower k (TruncatedPolyAlg k N) (TruncatedCarrier φ W) :=
  ⟨fun c a (v : W.V) ↦ by
    change W.ρ.asAlgebraHom (φ.symm (c • a)) v = c • W.ρ.asAlgebraHom (φ.symm a) v
    rw [map_smul, map_smul, LinearMap.smul_apply]⟩

/-- Finite $k$-dimensionality implies finite generation over $A_N$ on `TruncatedCarrier φ W`. -/
instance [Module.Finite k W] : Module.Finite (TruncatedPolyAlg k N) (TruncatedCarrier φ W) :=
  Module.Finite.of_restrictScalars_finite k _ _

/-- Categorical indecomposability of $W$ in `Rep k G` is equivalent to module indecomposability
of `TruncatedCarrier φ W` over $A_N$. -/
lemma indecomposable_iff :
    CategoryTheory.Indecomposable W ↔
      TauCeti.IsIndecomposableModule (TruncatedPolyAlg k N) (TruncatedCarrier φ W) := by
  rw [TauCeti.indecomposable_iff_idempotent_eq_zero_or_id,
    TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isIdempotentElem,
    Rep.isZero_iff, not_subsingleton_iff_nontrivial]
  refine and_congr_right fun _ ↦ ⟨fun h f hf ↦ ?_, fun h e he ↦ ?_⟩
  · let eRep : W ⟶ W := Rep.ofHom ⟨f.restrictScalars k, fun g ↦ LinearMap.ext fun (v : W.V) ↦ by
      have hsm := f.map_smul (φ (MonoidAlgebra.of k G g)) v
      change f (W.ρ.asAlgebraHom (φ.symm (φ (MonoidAlgebra.of k G g))) v) =
        W.ρ.asAlgebraHom (φ.symm (φ (MonoidAlgebra.of k G g))) (f v) at hsm
      rw [φ.symm_apply_apply, Representation.asAlgebraHom_of] at hsm
      exact hsm⟩
    rcases h eRep (by ext (v : W.V); exact LinearMap.congr_fun hf v) with h0 | h1
    · exact Or.inl (LinearMap.ext fun (v : W.V) ↦ congrArg (fun q : W ⟶ W ↦ q.hom v) h0)
    · exact Or.inr (LinearMap.ext fun (v : W.V) ↦ congrArg (fun q : W ⟶ W ↦ q.hom v) h1)
  · let f : Module.End (TruncatedPolyAlg k N) (TruncatedCarrier φ W) :=
      { e.hom.toLinearMap with
        map_smul' := fun a (v : W.V) ↦ Rep.to_Module_monoidAlgebra_map_aux W.V W.V W.ρ W.ρ
          e.hom.toLinearMap e.hom.2 (φ.symm a) v }
    rcases h f (LinearMap.ext fun (v : W.V) ↦ congrArg (fun q : W ⟶ W ↦ q.hom v) he) with h0 | h1
    · exact Or.inl (by ext (v : W.V); exact LinearMap.congr_fun h0 v)
    · exact Or.inr (by ext (v : W.V); exact LinearMap.congr_fun h1 v)

/-- Promote a `TruncatedPolyAlg k N`-linear equivalence to a `Rep.{v} k G` isomorphism. -/
noncomputable def isoOfLinearEquiv {W₁ W₂ : Rep.{v} k G}
    (e : TruncatedCarrier φ W₁ ≃ₗ[TruncatedPolyAlg k N] TruncatedCarrier φ W₂) :
    W₁ ≅ W₂ :=
  Rep.mkIso <| .mk (e.restrictScalars k) fun g ↦ LinearMap.ext fun (v : W₁.V) ↦ by
    have h := e.map_smul (φ (MonoidAlgebra.of k G g)) v
    change e (W₁.ρ.asAlgebraHom (φ.symm (φ (MonoidAlgebra.of k G g))) v) =
      W₂.ρ.asAlgebraHom (φ.symm (φ (MonoidAlgebra.of k G g))) (e v) at h
    rw [φ.symm_apply_apply, Representation.asAlgebraHom_of, Representation.asAlgebraHom_of] at h
    exact h

/-- Extract a `TruncatedPolyAlg k N`-linear equivalence from a `Rep.{v} k G` isomorphism. -/
noncomputable def linearEquivOfIso {W₁ W₂ : Rep.{v} k G} (e : W₁ ≅ W₂) :
    TruncatedCarrier φ W₁ ≃ₗ[TruncatedPolyAlg k N] TruncatedCarrier φ W₂ :=
  { (Representation.equivOfIso e).toLinearEquiv with
    map_smul' := fun a (v : W₁.V) ↦ Rep.to_Module_monoidAlgebra_map_aux W₁.V W₂.V W₁.ρ W₂.ρ
      e.hom.hom.toLinearMap e.hom.hom.2 (φ.symm a) v }

/-- Direct-sum compatibility for `TruncatedCarrier`. -/
noncomputable def directSumEquiv {s : ℕ} (P : Fin s → Rep.{v} k G) :
    TruncatedCarrier φ (directSum P) ≃ₗ[TruncatedPolyAlg k N]
      (⨁ i : Fin s, TruncatedCarrier φ (P i)) where
  toFun f := f
  invFun f := f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a f := by
    let f' : ⨁ i : Fin s, (P i).V := f
    ext i
    change (((Representation.directSum fun j ↦ (P j).ρ).asAlgebraHom (φ.symm a)) f') i =
      (P i).ρ.asAlgebraHom (φ.symm a) (f' i)
    induction φ.symm a using MonoidAlgebra.induction_on with
    | of g => simp [Representation.directSum_apply, DirectSum.lmap_apply]
    | add b₁ b₂ hb₁ hb₂ =>
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, DirectSum.add_apply,
        hb₁, hb₂]
    | smul c b hb =>
      rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, DirectSum.smul_apply, hb]

/-- Realize a `TruncatedPolyAlg k N`-module as an object of `Rep.{v} k G` via `φ`. -/
noncomputable def ofTruncatedMod (U : Type v) [AddCommGroup U] [Module k U]
    [Module (TruncatedPolyAlg k N) U] [IsScalarTower k (TruncatedPolyAlg k N) U] :
    Rep.{v} k G :=
  Rep.of (X := U)
    { toFun := fun g ↦
        { toFun := fun u ↦ φ (MonoidAlgebra.of k G g) • u
          map_add' := smul_add _
          map_smul' := fun c u ↦ by rw [RingHom.id_apply, smul_comm] }
      map_one' := LinearMap.ext fun u ↦ by simp [← MonoidAlgebra.one_def]
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun u ↦ by
        change φ (MonoidAlgebra.of k G (g₁ * g₂)) • u =
          φ (MonoidAlgebra.of k G g₁) • (φ (MonoidAlgebra.of k G g₂) • u)
        rw [map_mul, map_mul, mul_smul] }

/-- Identity `TruncatedPolyAlg k N`-linear equivalence
`TruncatedCarrier φ (ofTruncatedMod φ U) ≃ U`. -/
noncomputable def truncatedCarrierOfTruncatedModEquiv (U : Type v) [AddCommGroup U] [Module k U]
    [Module (TruncatedPolyAlg k N) U] [IsScalarTower k (TruncatedPolyAlg k N) U] :
    TruncatedCarrier φ (ofTruncatedMod φ U) ≃ₗ[TruncatedPolyAlg k N] U where
  toFun u := u
  invFun u := u
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a u := by
    let u₀ : (ofTruncatedMod φ U).V := u
    let uU : U := u
    have h : ∀ b : MonoidAlgebra k G,
        (((ofTruncatedMod φ U).ρ.asAlgebraHom b) u₀ : U) = φ b • uU := by
      intro b
      induction b using MonoidAlgebra.induction_on with
      | of g =>
        exact LinearMap.congr_fun (Representation.asAlgebraHom_of (ofTruncatedMod φ U).ρ g) u₀
      | add b₁ b₂ hb₁ hb₂ =>
        rw [map_add, map_add, LinearMap.add_apply, add_smul]
        exact congrArg₂ (· + ·) hb₁ hb₂
      | smul c b hb =>
        rw [map_smul, map_smul, LinearMap.smul_apply, smul_assoc]
        exact congrArg (c • ·) hb
    exact (h (φ.symm a)).trans (by rw [φ.apply_symm_apply]; rfl)

end TruncatedCarrier

/-- Canonical bijection classifying finite-dimensional indecomposable $k$-representations of a
cyclic group $G$ of order $p^n$ in characteristic $p$ by their $k$-dimension in
$\{1, \dots, p^n\}$. -/
noncomputable def indecomposableCyclicEquiv (k : Type v) {G : Type u} (p n : ℕ) [Field k]
    [CharP k p] [Fact p.Prime] [Group G] (g : G) (hg : Subgroup.zpowers g = ⊤)
    (hcard : Nat.card G = p ^ n) :
    FinDimIndecomposableIsoClass k G ≃ {r : ℕ // 1 ≤ r ∧ r ≤ p ^ n} :=
  let φ := MonoidAlgebra.cyclicAlgEquivTruncatedPoly k p n g hg hcard
  { toFun := Quotient.lift
      (fun M ↦ ⟨Module.finrank k M.1, by
        have : Module.Finite k M.1 := M.2.1
        obtain ⟨r, hr1, hrN, ⟨eU⟩⟩ := Polynomial.exists_uniserial_of_isIndecomposable k
          ((TruncatedCarrier.indecomposable_iff φ M.1).mp M.2.2)
        have hdim : Module.finrank k M.1 = r :=
          (eU.restrictScalars k).finrank_eq.trans
            (Polynomial.finrank_uniserialTruncatedModule k hrN)
        exact hdim ▸ ⟨hr1, hrN⟩⟩)
      (fun _ _ ⟨e⟩ ↦ Subtype.ext (Representation.equivOfIso e).toLinearEquiv.finrank_eq)
    invFun := fun r ↦ ⟦⟨TruncatedCarrier.ofTruncatedMod φ (UniserialTruncatedModule k (p ^ n) r.1),
      ⟨Polynomial.finite_uniserialTruncatedModule k (p ^ n) r.1,
       (TruncatedCarrier.indecomposable_iff φ _).mpr
         ((Polynomial.isIndecomposable_uniserialTruncatedModule k r.2.1 r.2.2).of_linearEquiv
           (TruncatedCarrier.truncatedCarrierOfTruncatedModEquiv φ _).symm)⟩⟩⟧
    left_inv := Quotient.ind fun M ↦ by
      have : Module.Finite k M.1 := M.2.1
      obtain ⟨r, _, hrN, ⟨eU⟩⟩ := Polynomial.exists_uniserial_of_isIndecomposable k
        ((TruncatedCarrier.indecomposable_iff φ M.1).mp M.2.2)
      have hdim : Module.finrank k M.1 = r :=
        (eU.restrictScalars k).finrank_eq.trans (Polynomial.finrank_uniserialTruncatedModule k hrN)
      let eIso := TruncatedCarrier.isoOfLinearEquiv φ
        ((TruncatedCarrier.truncatedCarrierOfTruncatedModEquiv φ _).trans eU.symm)
      exact Quotient.sound ⟨(eqToIso (congrArg
        (fun d ↦ TruncatedCarrier.ofTruncatedMod φ (UniserialTruncatedModule k (p ^ n) d)) hdim))
        ≪≫ eIso⟩
    right_inv := fun r ↦ Subtype.ext (Polynomial.finrank_uniserialTruncatedModule k r.2.2) }

@[simp, grind =]
theorem val_indecomposableCyclicEquiv_mk (k : Type v) {G : Type u} (p n : ℕ) [Field k]
    [CharP k p] [Fact p.Prime] [Group G] (g : G) (hg : Subgroup.zpowers g = ⊤)
    (hcard : Nat.card G = p ^ n) (M : {M : Rep.{v} k G // M.IsFinDimIndecomposable}) :
    (indecomposableCyclicEquiv k p n g hg hcard ⟦M⟧).1 = Module.finrank k M.1 := rfl

end TruncatedBridgeAndCyclic

end Rep
