module

public import PaperLib.LinearAlgebra.Grassmannian.AffineCounting
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Prime-Field Affine Furstenberg Sets and Exceptional Projection Sets

This module develops the foundational finite-field theory of discrete $(s, t; n, k; \lambda)$
affine Furstenberg sets and exceptional coset-projection sets over finite division rings $K$ of
cardinality $q = |K|$, working on canonical `AffineGrassmannian K k P` and `Grassmannian K m V`
carriers:

- **Admissibility (`IsFurstenbergAdmissible`)**: parameter range $1 \le k < n$, $0 \le s \le k$,
  $0 \le t \le (k + 1)(n - k)$, with exact $(n, k) = (2, 1)$ characterization.
- **Discrete affine Furstenberg sets (`IsAffineFurstenbergSet`)**: point sets $E \subseteq P$
  covered by a family $\mathcal{V} \subseteq \mathrm{Gr}^{\mathrm{aff}}_K(k, P)$ with
  $|\mathcal{V}| \ge \lambda q^t$ and slices $Y(A) \subseteq A$ of cardinality
  $|Y(A)| \ge \lambda q^s$, equipped with parameter monotonicity (`mono_lam`, `mono_s`, `mono_t`),
  functorial pushforward along injective affine maps (`image_of_injective`), equivalence
  invariance (`image_affineEquiv_iff`), full-space existence (`univ`), nonemptiness, single-plane
  lower bound (`ncard_ge_of_s_nonneg`), and incidence double-counting lower bound
  (`ncard_ge_incidence`).
- **Exceptional coset-projection sets (`exceptionalProjSet`)**: subspaces
  $U \in \mathrm{Gr}_K(m, V)$ satisfying $|\pi_U^*(A)| < q^s$, equipped with monotonicity in $s$
  and antimonotonicity in $A$, unconditional full-set characterization when $|A| < q^s$ or
  $q^{\dim_K V - m} < q^s$, and unconditional emptiness when $q^{s + m} \le |A|$.
- **Concrete $\mathbb{F}_2$ witnesses**: positive and negative witnesses on $\mathbb{F}_2^2$.

## Main definitions

* `PrimeFieldFurstenberg.IsFurstenbergAdmissible`: admissibility of discrete Furstenberg
  parameters $(s, t; n, k)$.
* `PrimeFieldFurstenberg.IsAffineFurstenbergSet`: discrete $(s, t; k; \lambda)$-affine
  Furstenberg sets in $P$.
* `PrimeFieldFurstenberg.exceptionalProjSet`: $s$-exceptional set of $m$-dimensional linear
  coset-projection subspaces for $A \subseteq V$.

## Main results

* `PrimeFieldFurstenberg.isFurstenbergAdmissible_two_one_iff`: exact planar admissibility
  characterization $(n, k) = (2, 1)$.
* `PrimeFieldFurstenberg.IsAffineFurstenbergSet.nonempty`,
  `PrimeFieldFurstenberg.IsAffineFurstenbergSet.one_le_ncard`,
  `PrimeFieldFurstenberg.IsAffineFurstenbergSet.mono_lam`,
  `PrimeFieldFurstenberg.IsAffineFurstenbergSet.mono_s`,
  `PrimeFieldFurstenberg.IsAffineFurstenbergSet.mono_t`,
  `PrimeFieldFurstenberg.IsAffineFurstenbergSet.mono_st`,
  `PrimeFieldFurstenberg.IsAffineFurstenbergSet.image_of_injective`,
  `PrimeFieldFurstenberg.isAffineFurstenbergSet_image_affineEquiv_iff`,
  `PrimeFieldFurstenberg.isAffineFurstenbergSet_univ`,
  `PrimeFieldFurstenberg.IsAffineFurstenbergSet.ncard_ge_of_s_nonneg`,
  `PrimeFieldFurstenberg.IsAffineFurstenbergSet.ncard_ge_incidence`.
* `PrimeFieldFurstenberg.exceptionalProjSet_mono_s`,
  `PrimeFieldFurstenberg.exceptionalProjSet_antimono_set`,
  `PrimeFieldFurstenberg.exceptionalProjSet_eq_univ_of_ncard_lt`,
  `PrimeFieldFurstenberg.exceptionalProjSet_eq_univ_of_codim_lt`,
  `PrimeFieldFurstenberg.exceptionalProjSet_eq_empty_of_pow_le_ncard`.
* `PrimeFieldFurstenberg.isAffineFurstenbergSet_univ_zmod_two`,
  `PrimeFieldFurstenberg.not_isAffineFurstenbergSet_singleton_zmod_two`,
  `PrimeFieldFurstenberg.exceptionalProjSet_univ_zmod_two_eq_univ`,
  `PrimeFieldFurstenberg.exceptionalProjSet_univ_zmod_two_eq_empty`.

## References

* T. Wolff, "Recent work connected with the Kakeya problem", in *Prospects in Mathematics*,
  AMS, 2003, `doi:10.1090/ulect/029/11`.
* G. Mockenhaupt and T. Tao, "Restriction and Kakeya phenomena for finite fields",
  *Duke Mathematical Journal*, 2004, `doi:10.1215/s0012-7094-04-12112-8`.
* J. S. Ellenberg, R. Oberlin, and T. Tao, "The Kakeya set and maximal conjectures for algebraic
  varieties over finite fields", *Mathematika*, 2009, `doi:10.1112/s0025579309000400`.
* L. Guth, *Polynomial Methods in Combinatorics*, AMS, 2016, `doi:10.1090/ulect/064`.
-/

public section

namespace PrimeFieldFurstenberg

open LinearAlgebra

section Admissibility

/-- Admissibility of discrete Furstenberg parameters $(s, t; n, k)$: $1 \le k < n$, $0 \le s \le k$,
and $0 \le t \le (k + 1)(n - k)$. -/
@[expose]
def IsFurstenbergAdmissible (s t : ℝ) (n k : ℕ) : Prop :=
  1 ≤ k ∧ k < n ∧ 0 ≤ s ∧ s ≤ k ∧ 0 ≤ t ∧ t ≤ ((k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ)

/-- Definitional unfolding of `IsFurstenbergAdmissible`. -/
theorem isFurstenbergAdmissible_def (s t : ℝ) (n k : ℕ) :
    IsFurstenbergAdmissible s t n k ↔
      1 ≤ k ∧ k < n ∧ 0 ≤ s ∧ s ≤ k ∧ 0 ≤ t ∧ t ≤ ((k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) :=
  Iff.rfl

/-- Characterization of `IsFurstenbergAdmissible`. -/
@[simp, grind =]
theorem isFurstenbergAdmissible_iff (s t : ℝ) (n k : ℕ) :
    IsFurstenbergAdmissible s t n k ↔
      1 ≤ k ∧ k < n ∧ 0 ≤ s ∧ s ≤ k ∧ 0 ≤ t ∧ t ≤ ((k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) :=
  Iff.rfl

/-- First dimension lower bound $1 \le k$ from admissibility. -/
theorem IsFurstenbergAdmissible.one_le_k {s t : ℝ} {n k : ℕ}
    (h : IsFurstenbergAdmissible s t n k) : 1 ≤ k :=
  h.1

/-- Ambient dimension bound $k < n$ from admissibility. -/
theorem IsFurstenbergAdmissible.k_lt_n {s t : ℝ} {n k : ℕ}
    (h : IsFurstenbergAdmissible s t n k) : k < n :=
  h.2.1

/-- Nonnegativity $0 \le s$ from admissibility. -/
theorem IsFurstenbergAdmissible.s_nonneg {s t : ℝ} {n k : ℕ}
    (h : IsFurstenbergAdmissible s t n k) : 0 ≤ s :=
  h.2.2.1

/-- Upper bound $s \le k$ from admissibility. -/
theorem IsFurstenbergAdmissible.s_le {s t : ℝ} {n k : ℕ}
    (h : IsFurstenbergAdmissible s t n k) : s ≤ k :=
  h.2.2.2.1

/-- Nonnegativity $0 \le t$ from admissibility. -/
theorem IsFurstenbergAdmissible.t_nonneg {s t : ℝ} {n k : ℕ}
    (h : IsFurstenbergAdmissible s t n k) : 0 ≤ t :=
  h.2.2.2.2.1

/-- Upper bound $t \le (k + 1)(n - k)$ from admissibility. -/
theorem IsFurstenbergAdmissible.t_le {s t : ℝ} {n k : ℕ}
    (h : IsFurstenbergAdmissible s t n k) : t ≤ ((k + 1 : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) :=
  h.2.2.2.2.2

/-- Exact characterization of planar admissibility $(s, t; 2, 1)$: $0 \le s \le 1$ and
$0 \le t \le 2$. -/
theorem isFurstenbergAdmissible_two_one_iff (s t : ℝ) :
    IsFurstenbergAdmissible s t 2 1 ↔ 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 2 := by
  simp [isFurstenbergAdmissible_iff]

/-- Every $(s, t) \in (0, 1] \times (0, 2]$ is $(2, 1)$-admissible. -/
theorem isFurstenbergAdmissible_two_one_of_mem_Ioc {s t : ℝ}
    (hs : s ∈ Set.Ioc (0 : ℝ) 1) (ht : t ∈ Set.Ioc (0 : ℝ) 2) :
    IsFurstenbergAdmissible s t 2 1 :=
  (isFurstenbergAdmissible_two_one_iff s t).mpr ⟨hs.1.le, hs.2, ht.1.le, ht.2⟩

end Admissibility

section AffineFurstenbergSetCore

/-- A subset $E \subseteq P$ of a finite-dimensional affine space $P$ over a finite division ring
$K$ (with $q = |K|$) is a discrete $(s, t; k; \lambda)$-affine Furstenberg set if
$0 < \lambda \le 1$ and there exist a family
$\mathcal{V} \subseteq \mathrm{Gr}^{\mathrm{aff}}_K(k, P)$ with $|\mathcal{V}| \ge \lambda q^t$
and slices $Y(A) \subseteq A$ with $|Y(A)| \ge \lambda q^s$ such that
$E = \bigcup_{A \in \mathcal{V}} Y(A)$. -/
@[expose]
def IsAffineFurstenbergSet (K : Type*) [DivisionRing K] (k : ℕ) (s t lam : ℝ)
    {V P : Type*} [AddCommGroup V] [Module K V] [AddTorsor V P]
    (E : Set P) : Prop :=
  0 < lam ∧ lam ≤ 1 ∧
    ∃ (Vfam : Set (AffineGrassmannian K k P)) (Y : AffineGrassmannian K k P → Set P),
      lam * (Nat.card K : ℝ) ^ t ≤ (Vfam.ncard : ℝ) ∧
      (∀ A ∈ Vfam, Y A ⊆ (A : Set P) ∧ lam * (Nat.card K : ℝ) ^ s ≤ ((Y A).ncard : ℝ)) ∧
      E = ⋃ A ∈ Vfam, Y A

section BasicAPI

variable {K : Type*} [DivisionRing K] {k : ℕ} {s t lam : ℝ} {V P : Type*}
  [AddCommGroup V] [Module K V] [AddTorsor V P] {E : Set P}

/-- Definitional unfolding of `IsAffineFurstenbergSet`. -/
theorem isAffineFurstenbergSet_def :
    IsAffineFurstenbergSet K k s t lam E ↔
      0 < lam ∧ lam ≤ 1 ∧
        ∃ (Vfam : Set (AffineGrassmannian K k P)) (Y : AffineGrassmannian K k P → Set P),
          lam * (Nat.card K : ℝ) ^ t ≤ (Vfam.ncard : ℝ) ∧
          (∀ A ∈ Vfam, Y A ⊆ (A : Set P) ∧ lam * (Nat.card K : ℝ) ^ s ≤ ((Y A).ncard : ℝ)) ∧
          E = ⋃ A ∈ Vfam, Y A :=
  Iff.rfl

/-- Characterization of `IsAffineFurstenbergSet`. -/
theorem isAffineFurstenbergSet_iff :
    IsAffineFurstenbergSet K k s t lam E ↔
      0 < lam ∧ lam ≤ 1 ∧
        ∃ (Vfam : Set (AffineGrassmannian K k P)) (Y : AffineGrassmannian K k P → Set P),
          lam * (Nat.card K : ℝ) ^ t ≤ (Vfam.ncard : ℝ) ∧
          (∀ A ∈ Vfam, Y A ⊆ (A : Set P) ∧ lam * (Nat.card K : ℝ) ^ s ≤ ((Y A).ncard : ℝ)) ∧
          E = ⋃ A ∈ Vfam, Y A :=
  Iff.rfl

/-- Positivity $0 < \lambda$ of the density parameter for an affine Furstenberg set. -/
theorem IsAffineFurstenbergSet.lam_pos (hE : IsAffineFurstenbergSet K k s t lam E) : 0 < lam :=
  hE.1

/-- Upper bound $\lambda \le 1$ of the density parameter for an affine Furstenberg set. -/
theorem IsAffineFurstenbergSet.lam_le_one (hE : IsAffineFurstenbergSet K k s t lam E) : lam ≤ 1 :=
  hE.2.1

/-- Functoriality under injective affine maps $f : P \to^a_K P_2$: the image $f(E)$ of an
affine $(s, t; k; \lambda)$-Furstenberg set is again an affine $(s, t; k; \lambda)$-Furstenberg
set. -/
theorem IsAffineFurstenbergSet.image_of_injective {W P₂ : Type*} [AddCommGroup W] [Module K W]
    [AddTorsor W P₂] (f : P →ᵃ[K] P₂) (hf : Function.Injective f)
    (hE : IsAffineFurstenbergSet K k s t lam E) :
    IsAffineFurstenbergSet K k s t lam (f '' E) := by
  rcases hE with ⟨hlam, hlam1, Vfam, Y, hVcard, hY, rfl⟩
  let g : AffineGrassmannian K k P → AffineGrassmannian K k P₂ := AffineGrassmannian.map f hf
  have hg : Function.Injective g := AffineGrassmannian.map_injective f hf
  let Vfam' : Set (AffineGrassmannian K k P₂) := g '' Vfam
  let Y' : AffineGrassmannian K k P₂ → Set P₂ := fun B ↦ ⋃ A ∈ Vfam, ⋃ (_ : g A = B), f '' Y A
  have hY'_eq : ∀ A ∈ Vfam, Y' (g A) = f '' Y A := fun A hAV ↦ by
    ext y
    simp only [Y', Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨A', _, hEq, hy⟩ ↦ hg hEq ▸ hy, fun hy ↦ ⟨A, hAV, rfl, hy⟩⟩
  refine ⟨hlam, hlam1, Vfam', Y', ?_, ?_, ?_⟩
  · rwa [Set.ncard_image_of_injective Vfam hg]
  · rintro B ⟨A, hAV, rfl⟩
    rw [hY'_eq A hAV]
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      change f x ∈ AffineGrassmannian.map f hf A
      rw [AffineGrassmannian.mem_map]
      exact ⟨x, (hY A hAV).1 hx, rfl⟩
    · rw [Set.ncard_image_of_injective (Y A) hf]
      exact (hY A hAV).2
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [Set.mem_iUnion, exists_prop] at hx
      rcases hx with ⟨A, hAV, hxY⟩
      refine Set.mem_biUnion (Set.mem_image_of_mem g hAV) ?_
      rw [hY'_eq A hAV]
      exact Set.mem_image_of_mem f hxY
    · intro hy
      simp only [Set.mem_iUnion, exists_prop] at hy
      rcases hy with ⟨B, ⟨A, hAV, rfl⟩, hyB⟩
      rw [hY'_eq A hAV] at hyB
      rcases hyB with ⟨x, hx, rfl⟩
      exact ⟨x, Set.mem_biUnion hAV hx, rfl⟩

/-- Affine equivalence invariance of `IsAffineFurstenbergSet`. -/
@[simp]
theorem isAffineFurstenbergSet_image_affineEquiv_iff {W P₂ : Type*} [AddCommGroup W]
    [Module K W] [AddTorsor W P₂] (e : P ≃ᵃ[K] P₂) :
    IsAffineFurstenbergSet K k s t lam (e '' E) ↔ IsAffineFurstenbergSet K k s t lam E := by
  constructor
  · intro h
    have h2 := h.image_of_injective e.symm.toAffineMap (fun _ _ hxy ↦ e.symm.injective hxy)
    have himg : (e.symm.toAffineMap '' (e '' E)) = E := by
      ext x
      simp
    rwa [himg] at h2
  · intro h
    exact h.image_of_injective e.toAffineMap (fun _ _ hxy ↦ e.injective hxy)

end BasicAPI

section FiniteFieldAPI

variable {K : Type*} [DivisionRing K] [Finite K]

private lemma one_lt_natCard_real : (1 : ℝ) < (Nat.card K : ℝ) := by
  exact_mod_cast (Finite.one_lt_card : 1 < Nat.card K)

private lemma natCard_real_pos : (0 : ℝ) < (Nat.card K : ℝ) :=
  zero_lt_one.trans (one_lt_natCard_real (K := K))

variable {k : ℕ} {s t lam : ℝ} {V P : Type*} [AddCommGroup V] [Module K V]
  [AddTorsor V P] {E : Set P}

/-- Every affine $(s, t; k; \lambda)$-Furstenberg set is nonempty (and has cardinality at least $1$)
whenever $0 \le s$ and $0 \le t$, indeed for arbitrary real $s, t$. -/
theorem IsAffineFurstenbergSet.nonempty (hE : IsAffineFurstenbergSet K k s t lam E) :
    E.Nonempty := by
  rcases hE with ⟨hlam, _, Vfam, Y, hVcard, hY, rfl⟩
  have hqpos : (0 : ℝ) < (Nat.card K : ℝ) := natCard_real_pos (K := K)
  have hVpos : (0 : ℝ) < (Vfam.ncard : ℝ) :=
    lt_of_lt_of_le (mul_pos hlam (Real.rpow_pos_of_pos hqpos t)) hVcard
  have hVne : Vfam.Nonempty := Set.nonempty_of_ncard_ne_zero (by
    intro h0
    simp [h0] at hVpos)
  obtain ⟨A, hAV⟩ := hVne
  have hYpos : (0 : ℝ) < ((Y A).ncard : ℝ) :=
    lt_of_lt_of_le (mul_pos hlam (Real.rpow_pos_of_pos hqpos s)) (hY A hAV).2
  have hYne : (Y A).Nonempty := Set.nonempty_of_ncard_ne_zero (by
    intro h0
    simp [h0] at hYpos)
  obtain ⟨x, hx⟩ := hYne
  exact ⟨x, Set.mem_biUnion hAV hx⟩

/-- Monotonicity in $\lambda$: lowering $\lambda' \le \lambda$ (with $0 < \lambda'$) preserves
`IsAffineFurstenbergSet`. -/
theorem IsAffineFurstenbergSet.mono_lam {lam' : ℝ} (hlam' : 0 < lam') (hle : lam' ≤ lam)
    (hE : IsAffineFurstenbergSet K k s t lam E) :
    IsAffineFurstenbergSet K k s t lam' E := by
  rcases hE with ⟨_, hlam1, Vfam, Y, hVcard, hY, hEq⟩
  have hqpos : (0 : ℝ) < (Nat.card K : ℝ) := natCard_real_pos (K := K)
  refine ⟨hlam', hle.trans hlam1, Vfam, Y, ?_, fun A hA ↦ ⟨(hY A hA).1, ?_⟩, hEq⟩
  · exact (mul_le_mul_of_nonneg_right hle (Real.rpow_pos_of_pos hqpos t).le).trans hVcard
  · exact (mul_le_mul_of_nonneg_right hle (Real.rpow_pos_of_pos hqpos s).le).trans (hY A hA).2

/-- Monotonicity in $s$: lowering $s' \le s$ preserves `IsAffineFurstenbergSet`. -/
theorem IsAffineFurstenbergSet.mono_s {s' : ℝ} (hs : s' ≤ s)
    (hE : IsAffineFurstenbergSet K k s t lam E) :
    IsAffineFurstenbergSet K k s' t lam E := by
  rcases hE with ⟨hlam, hlam1, Vfam, Y, hVcard, hY, hEq⟩
  have hq1 : (1 : ℝ) ≤ (Nat.card K : ℝ) := (one_lt_natCard_real (K := K)).le
  refine ⟨hlam, hlam1, Vfam, Y, hVcard, fun A hA ↦ ⟨(hY A hA).1, ?_⟩, hEq⟩
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hs) hlam.le).trans
    (hY A hA).2

/-- Monotonicity in $t$: lowering $t' \le t$ preserves `IsAffineFurstenbergSet`. -/
theorem IsAffineFurstenbergSet.mono_t {t' : ℝ} (ht : t' ≤ t)
    (hE : IsAffineFurstenbergSet K k s t lam E) :
    IsAffineFurstenbergSet K k s t' lam E := by
  rcases hE with ⟨hlam, hlam1, Vfam, Y, hVcard, hY, hEq⟩
  have hq1 : (1 : ℝ) ≤ (Nat.card K : ℝ) := (one_lt_natCard_real (K := K)).le
  refine ⟨hlam, hlam1, Vfam, Y, ?_, hY, hEq⟩
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 ht) hlam.le).trans hVcard

/-- Joint monotonicity in $(s, t)$. -/
theorem IsAffineFurstenbergSet.mono_st {s' t' : ℝ} (hs : s' ≤ s) (ht : t' ≤ t)
    (hE : IsAffineFurstenbergSet K k s t lam E) :
    IsAffineFurstenbergSet K k s' t' lam E :=
  (hE.mono_s hs).mono_t ht

variable [FiniteDimensional K V]

/-- Every affine Furstenberg set has cardinality at least $1$. -/
theorem IsAffineFurstenbergSet.one_le_ncard (hE : IsAffineFurstenbergSet K k s t lam E) :
    (1 : ℝ) ≤ (E.ncard : ℝ) := by
  have hfin : E.Finite := by
    have : Module.Finite K (⊤ : AffineSubspace K P).direction :=
      Module.Finite.equiv (LinearEquiv.ofEq _ _ (AffineSubspace.direction_top K V P)).symm
    have : Finite (⊤ : AffineSubspace K P) := AffineSubspace.finite_of_moduleFinite ⊤
    have : Finite P := Finite.of_equiv (⊤ : AffineSubspace K P) (Equiv.Set.univ P)
    exact Set.toFinite E
  exact_mod_cast (hE.nonempty.ncard_pos hfin)

/-- For any $k \le \dim_K V$, $s \le k$, and $t \le (k + 1)(\dim_K V - k)$, the whole
affine space `Set.univ : Set P` is a $(s, t; k; 1)$-affine Furstenberg set. -/
theorem isAffineFurstenbergSet_univ (hk : k ≤ Module.finrank K V)
    (hs : s ≤ k) (ht : t ≤ ((k + 1 : ℕ) : ℝ) * ((Module.finrank K V - k : ℕ) : ℝ)) :
    IsAffineFurstenbergSet K k s t 1 (Set.univ : Set P) := by
  refine ⟨zero_lt_one, le_rfl, Set.univ, fun A ↦ (A : Set P), ?_, ?_, ?_⟩
  · rw [one_mul, Set.ncard_univ]
    have hq1 : (1 : ℝ) ≤ (Nat.card K : ℝ) := (one_lt_natCard_real (K := K)).le
    have hpow := Real.rpow_le_rpow_of_exponent_le hq1 ht
    rw [← Nat.cast_mul, Real.rpow_natCast] at hpow
    exact hpow.trans (PaperLib.LinearAlgebra.AffineGrassmannian.pow_le_natCard hk)
  · intro A _
    refine ⟨Set.Subset.rfl, ?_⟩
    rw [one_mul, AffineGrassmannian.ncard_carrier_eq_pow A, Nat.cast_pow]
    have hq1 : (1 : ℝ) ≤ (Nat.card K : ℝ) := (one_lt_natCard_real (K := K)).le
    exact (Real.rpow_le_rpow_of_exponent_le hq1 hs).trans (by rw [Real.rpow_natCast])
  · ext x
    simp only [Set.mem_univ, Set.mem_iUnion, exists_prop, true_and, true_iff]
    have hqpos : (0 : ℝ) < (Nat.card K : ℝ) := natCard_real_pos (K := K)
    have hcardpos : 0 < Nat.card (Grassmannian K k V) := by
      exact_mod_cast lt_of_lt_of_le
        (Real.rpow_pos_of_pos hqpos _ |>.trans_eq (Real.rpow_natCast _ _))
        (PaperLib.Grassmannian.pow_le_natCard (K := K) (V := V) hk)
    obtain ⟨U⟩ := Nat.card_pos_iff.mp hcardpos |>.1
    exact ⟨AffineGrassmannian.mk' x U, AffineGrassmannian.self_mem_mk' x U⟩

end FiniteFieldAPI

end AffineFurstenbergSetCore

section BasicLowerBounds

variable {K : Type*} [DivisionRing K] [Finite K] {k : ℕ} {s t lam : ℝ} {V P : Type*}
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddTorsor V P] {E : Set P}

omit [Finite K] [FiniteDimensional K V] in
private lemma ncard_mem_affineGrassmannian_eq (x : P) :
    Nat.card {A : AffineGrassmannian K k P // x ∈ A} =
      Nat.card (Grassmannian K k V) := by
  let e : {A : AffineGrassmannian K k P // x ∈ A} ≃ Grassmannian K k V :=
    { toFun := fun ⟨A, _⟩ ↦ A.direction
      invFun := fun U ↦ ⟨AffineGrassmannian.mk' x U, AffineGrassmannian.self_mem_mk' x U⟩
      left_inv := fun ⟨A, hx⟩ ↦ Subtype.ext (AffineGrassmannian.mk'_direction hx)
      right_inv := fun U ↦ AffineGrassmannian.direction_mk' x U }
  exact Nat.card_congr e

/-- Single-plane lower bound: every $(s, t; k; \lambda)$-Furstenberg set satisfies
$|E| \ge \lambda |K|^s$. -/
theorem IsAffineFurstenbergSet.ncard_ge_of_s_nonneg
    (hE : IsAffineFurstenbergSet K k s t lam E) :
    lam * (Nat.card K : ℝ) ^ s ≤ (E.ncard : ℝ) := by
  rcases hE with ⟨hlam, _, Vfam, Y, hVcard, hY, rfl⟩
  have hqpos : (0 : ℝ) < (Nat.card K : ℝ) := natCard_real_pos (K := K)
  have hVpos : (0 : ℝ) < (Vfam.ncard : ℝ) :=
    lt_of_lt_of_le (mul_pos hlam (Real.rpow_pos_of_pos hqpos t)) hVcard
  have hVne : Vfam.Nonempty := Set.nonempty_of_ncard_ne_zero (by
    intro h0
    simp [h0] at hVpos)
  obtain ⟨A, hAV⟩ := hVne
  have hfinE : (⋃ B ∈ Vfam, Y B).Finite := by
    have : Module.Finite K (⊤ : AffineSubspace K P).direction :=
      Module.Finite.equiv (LinearEquiv.ofEq _ _ (AffineSubspace.direction_top K V P)).symm
    have : Finite (⊤ : AffineSubspace K P) := AffineSubspace.finite_of_moduleFinite ⊤
    have : Finite P := Finite.of_equiv (⊤ : AffineSubspace K P) (Equiv.Set.univ P)
    exact Set.toFinite _
  have hsub : Y A ⊆ ⋃ B ∈ Vfam, Y B := Set.subset_biUnion_of_mem hAV
  have hle : (Y A).ncard ≤ (⋃ B ∈ Vfam, Y B).ncard := Set.ncard_le_ncard hsub hfinE
  exact (hY A hAV).2.trans (by exact_mod_cast hle)

/-- Incidence double-counting lower bound: when $k \le \dim_K V$, every
$(s, t; k; \lambda)$-Furstenberg set $E \subseteq P$ satisfies
$\lambda^2 |K|^{s + t} \le e^2 |K|^{k(\dim_K V - k)} |E|$, and hence
$(\lambda^2 / e^2) |K|^{s + t - k(\dim_K V - k)} \le |E|$. -/
theorem IsAffineFurstenbergSet.ncard_ge_incidence (hk : k ≤ Module.finrank K V)
    (hE : IsAffineFurstenbergSet K k s t lam E) :
    (lam ^ 2 / Real.exp 2) *
        (Nat.card K : ℝ) ^ (s + t - (k * (Module.finrank K V - k) : ℕ)) ≤
      (E.ncard : ℝ) := by
  classical
  rcases hE with ⟨hlam, _, Vfam, Y, hVcard, hY, rfl⟩
  have hqpos : (0 : ℝ) < (Nat.card K : ℝ) := natCard_real_pos (K := K)
  have hP_fin : Finite P := by
    have : Module.Finite K (⊤ : AffineSubspace K P).direction :=
      Module.Finite.equiv (LinearEquiv.ofEq _ _ (AffineSubspace.direction_top K V P)).symm
    have : Finite (⊤ : AffineSubspace K P) := AffineSubspace.finite_of_moduleFinite ⊤
    exact Finite.of_equiv (⊤ : AffineSubspace K P) (Equiv.Set.univ P)
  have hV_fin : Fintype (AffineGrassmannian K k P) := Fintype.ofFinite _
  have hP_fintype : Fintype P := Fintype.ofFinite P
  let Eset : Finset P := Finset.univ.filter (· ∈ ⋃ A ∈ Vfam, Y A)
  let Vfin : Finset (AffineGrassmannian K k P) := Finset.univ.filter (· ∈ Vfam)
  let Yfin (A : AffineGrassmannian K k P) : Finset P := Finset.univ.filter (· ∈ Y A)
  have hEset_card : Eset.card = (⋃ A ∈ Vfam, Y A).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [Eset]
  have hVfin_card : Vfin.card = Vfam.ncard := by
    rw [← Set.ncard_coe_finset]
    simp [Vfin]
  have hYfin_card : ∀ A : AffineGrassmannian K k P, (Yfin A).card = (Y A).ncard := fun A ↦ by
    rw [← Set.ncard_coe_finset]
    simp [Yfin]
  have hinc :
      ∑ A ∈ Vfin, ((Y A).ncard : ℝ) ≤
        (Eset.card : ℝ) * (Nat.card (Grassmannian K k V) : ℝ) := by
    have hnat :
        ∑ A ∈ Vfin, (Yfin A).card ≤
          Eset.card * Nat.card (Grassmannian K k V) := by
      calc ∑ A ∈ Vfin, (Yfin A).card
          = ∑ A ∈ Vfin, ∑ x ∈ Eset, if x ∈ Yfin A then 1 else 0 := by
            refine Finset.sum_congr rfl fun A hA ↦ ?_
            rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
            have hinter : Eset ∩ Yfin A = Yfin A := by
              rw [Finset.inter_eq_right]
              intro x hx
              simp only [Eset, Yfin, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              exact Set.mem_biUnion (Finset.mem_filter.mp hA).2 hx
            rw [hinter]
            simp
        _ = ∑ x ∈ Eset, ∑ A ∈ Vfin, if x ∈ Yfin A then 1 else 0 :=
            Finset.sum_comm
        _ ≤ ∑ _x ∈ Eset, Nat.card (Grassmannian K k V) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            have hle_filter :
                (∑ A ∈ Vfin, if x ∈ Yfin A then 1 else 0) ≤
                  (Finset.univ.filter (fun A : AffineGrassmannian K k P ↦ x ∈ A)).card := by
              rw [Finset.sum_boole]
              exact_mod_cast Finset.card_le_card (fun A hA ↦ by
                rw [Finset.mem_filter] at hA ⊢
                refine ⟨Finset.mem_univ _, ?_⟩
                simp only [Yfin, Vfin, Finset.mem_filter, Finset.mem_univ, true_and] at hA
                exact (hY A hA.1).1 hA.2)
            refine hle_filter.trans ?_
            rw [← ncard_mem_affineGrassmannian_eq (K := K) (k := k) x, Nat.card_eq_fintype_card,
              Fintype.card_subtype]
        _ = Eset.card * Nat.card (Grassmannian K k V) := by
            rw [Finset.sum_const, smul_eq_mul]
    have hnat' :
        ∑ A ∈ Vfin, (Y A).ncard ≤ Eset.card * Nat.card (Grassmannian K k V) := by
      simpa [Finset.sum_congr rfl fun A _ ↦ hYfin_card A] using hnat
    exact_mod_cast hnat'
  have hLHS : lam ^ 2 * (Nat.card K : ℝ) ^ (s + t) ≤ ∑ A ∈ Vfin, ((Y A).ncard : ℝ) := by
    have hsum1 :
        (Vfam.ncard : ℝ) * (lam * (Nat.card K : ℝ) ^ s) ≤ ∑ A ∈ Vfin, ((Y A).ncard : ℝ) := by
      calc (Vfam.ncard : ℝ) * (lam * (Nat.card K : ℝ) ^ s)
          = (Vfin.card : ℝ) * (lam * (Nat.card K : ℝ) ^ s) := by
            rw [hVfin_card]
        _ = ∑ _A ∈ Vfin, lam * (Nat.card K : ℝ) ^ s := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ A ∈ Vfin, ((Y A).ncard : ℝ) := by
            refine Finset.sum_le_sum fun A hA ↦
              (hY A (Finset.mem_filter.mp hA).2).2
    have hmul : lam * (Nat.card K : ℝ) ^ t * (lam * (Nat.card K : ℝ) ^ s) ≤
        (Vfam.ncard : ℝ) * (lam * (Nat.card K : ℝ) ^ s) :=
      mul_le_mul_of_nonneg_right hVcard (mul_nonneg hlam.le (Real.rpow_pos_of_pos hqpos s).le)
    calc lam ^ 2 * (Nat.card K : ℝ) ^ (s + t)
        = lam * (Nat.card K : ℝ) ^ t * (lam * (Nat.card K : ℝ) ^ s) := by
          rw [Real.rpow_add hqpos]
          ring
      _ ≤ ∑ A ∈ Vfin, ((Y A).ncard : ℝ) := hmul.trans hsum1
  have hGr : (Nat.card (Grassmannian K k V) : ℝ) ≤
      Real.exp 2 * (Nat.card K : ℝ) ^ ((k * (Module.finrank K V - k) : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact PaperLib.Grassmannian.natCard_le_exp_two_mul_pow (K := K) (V := V) hk
  have hE_eq : (Eset.card : ℝ) = ((⋃ A ∈ Vfam, Y A).ncard : ℝ) := by
    exact_mod_cast hEset_card
  rw [← hE_eq]
  have hprod : lam ^ 2 * (Nat.card K : ℝ) ^ (s + t) ≤
      (Eset.card : ℝ) *
        (Real.exp 2 * (Nat.card K : ℝ) ^ ((k * (Module.finrank K V - k) : ℕ) : ℝ)) := by
    refine (hLHS.trans hinc).trans ?_
    exact mul_le_mul_of_nonneg_left hGr (Nat.cast_nonneg _)
  have hexp_pos : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
  have hqkn_pos : (0 : ℝ) < (Nat.card K : ℝ) ^ ((k * (Module.finrank K V - k) : ℕ) : ℝ) :=
    Real.rpow_pos_of_pos hqpos _
  rw [Real.rpow_sub hqpos]
  calc (lam ^ 2 / Real.exp 2) *
        ((Nat.card K : ℝ) ^ (s + t) /
          (Nat.card K : ℝ) ^ ((k * (Module.finrank K V - k) : ℕ) : ℝ))
      = (lam ^ 2 * (Nat.card K : ℝ) ^ (s + t)) /
          (Real.exp 2 * (Nat.card K : ℝ) ^ ((k * (Module.finrank K V - k) : ℕ) : ℝ)) := by ring
    _ ≤ (Eset.card : ℝ) := (div_le_iff₀ (mul_pos hexp_pos hqkn_pos)).mpr hprod

end BasicLowerBounds

section ExceptionalProjSetSection

/-- The $s$-exceptional set of $m$-dimensional linear coset-projection subspaces for $A \subseteq V$
over a finite division ring $K$ of cardinality $q = |K|$:
$E_s(A; m) := \{U \in \mathrm{Gr}_K(m, V) \mid |\pi_U^*(A)| < q^s\}$.
When $\dim_K V = n$ and $m = n - k$, this matches $E_s(A; n, k)$. -/
@[expose]
def exceptionalProjSet (K : Type*) [DivisionRing K] (m : ℕ) (s : ℝ)
    {V : Type*} [AddCommGroup V] [Module K V] (A : Set V) :
    Set (Grassmannian K m V) :=
  {U : Grassmannian K m V |
    ((Grassmannian.cosetImage (P := V) U A).ncard : ℝ) < (Nat.card K : ℝ) ^ s}

section ExceptionalProjBasic

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Definitional unfolding of `exceptionalProjSet`. -/
theorem exceptionalProjSet_def (m : ℕ) (s : ℝ) (A : Set V) :
    exceptionalProjSet K m s A =
      {U : Grassmannian K m V |
        ((Grassmannian.cosetImage (P := V) U A).ncard : ℝ) < (Nat.card K : ℝ) ^ s} :=
  rfl

/-- Membership characterization for `exceptionalProjSet`. -/
@[simp, grind =]
theorem mem_exceptionalProjSet_iff {m : ℕ} {s : ℝ} {A : Set V} {U : Grassmannian K m V} :
    U ∈ exceptionalProjSet K m s A ↔
      ((Grassmannian.cosetImage (P := V) U A).ncard : ℝ) < (Nat.card K : ℝ) ^ s :=
  Iff.rfl

end ExceptionalProjBasic

section ExceptionalProjFinite

variable {K V : Type*} [DivisionRing K] [Finite K] [AddCommGroup V] [Module K V]

/-- Monotonicity of `exceptionalProjSet` in the threshold $s$. -/
theorem exceptionalProjSet_mono_s {m : ℕ} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (A : Set V) :
    exceptionalProjSet K m s₁ A ⊆ exceptionalProjSet K m s₂ A := by
  intro U hU
  rw [mem_exceptionalProjSet_iff] at hU ⊢
  have hq1 : (1 : ℝ) ≤ (Nat.card K : ℝ) := (one_lt_natCard_real (K := K)).le
  exact hU.trans_le (Real.rpow_le_rpow_of_exponent_le hq1 hs)

variable [FiniteDimensional K V]

/-- Antimonotonicity of `exceptionalProjSet` in the point set $A$. -/
theorem exceptionalProjSet_antimono_set (m : ℕ) (s : ℝ) {A B : Set V} (hAB : A ⊆ B) :
    exceptionalProjSet K m s B ⊆ exceptionalProjSet K m s A := by
  intro U hU
  rw [mem_exceptionalProjSet_iff] at hU ⊢
  have : Finite V := Module.finite_of_finite K
  have hcoset_fin : Finite (AffineGrassmannian K m V) := inferInstance
  have hle : (Grassmannian.cosetImage (P := V) U A).ncard ≤
      (Grassmannian.cosetImage (P := V) U B).ncard :=
    Set.ncard_le_ncard (Grassmannian.cosetImage_mono U hAB) (Set.toFinite _)
  exact (by exact_mod_cast hle :
    ((Grassmannian.cosetImage (P := V) U A).ncard : ℝ) ≤ _).trans_lt hU

/-- Type 1 full-set criterion (point-count form): if $|A| < |K|^s$, then every
$U \in \mathrm{Gr}_K(m, V)$ lies in `exceptionalProjSet K m s A`. -/
theorem exceptionalProjSet_eq_univ_of_ncard_lt {m : ℕ} {s : ℝ} {A : Set V}
    (hA : (A.ncard : ℝ) < (Nat.card K : ℝ) ^ s) :
    exceptionalProjSet K m s A = Set.univ := by
  ext U
  simp only [Set.mem_univ, iff_true, mem_exceptionalProjSet_iff]
  have hV_fin : Finite V := Module.finite_of_finite K
  have hnc : (Grassmannian.cosetImage (P := V) U A).ncard ≤ A.ncard := by
    rw [Grassmannian.cosetImage_def]
    exact Set.ncard_image_le (Set.toFinite A)
  exact (by exact_mod_cast hnc :
    ((Grassmannian.cosetImage (P := V) U A).ncard : ℝ) ≤ _).trans_lt hA

/-- Type 1 full-set criterion (codimension form): if $|K|^{\dim_K V - m} < |K|^s$, then every
$U \in \mathrm{Gr}_K(m, V)$ lies in `exceptionalProjSet K m s A`. -/
theorem exceptionalProjSet_eq_univ_of_codim_lt {m : ℕ} {s : ℝ}
    (hs : ((Nat.card K : ℝ) ^ ((Module.finrank K V - m : ℕ) : ℝ)) < (Nat.card K : ℝ) ^ s)
    (A : Set V) :
    exceptionalProjSet K m s A = Set.univ := by
  classical
  ext U
  simp only [Set.mem_univ, iff_true, mem_exceptionalProjSet_iff]
  have hsub : Grassmannian.cosetImage (P := V) U A ⊆
      {B : AffineGrassmannian K m V | B.direction = U} := by
    rintro B ⟨x, _, rfl⟩
    exact Grassmannian.direction_cosetMap U x
  have hfin : ({B : AffineGrassmannian K m V | B.direction = U} : Set _).Finite :=
    Set.toFinite _
  have hnc : (Grassmannian.cosetImage (P := V) U A).ncard ≤
      Nat.card {B : AffineGrassmannian K m V // B.direction = U} := by
    have h1 := Set.ncard_le_ncard hsub hfin
    rwa [← Nat.card_coe_set_eq] at h1
  rw [PaperLib.LinearAlgebra.AffineGrassmannian.natCard_fiber_direction_eq (P := V) U] at hnc
  have hcast : ((Grassmannian.cosetImage (P := V) U A).ncard : ℝ) ≤
      (Nat.card K : ℝ) ^ ((Module.finrank K V - m : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hnc
  exact hcast.trans_lt hs

/-- Type 4 empty-set criterion: if $|K|^{s + m} \le |A|$, then `exceptionalProjSet K m s A = ∅`. -/
theorem exceptionalProjSet_eq_empty_of_pow_le_ncard {m : ℕ} {s : ℝ} {A : Set V}
    (hA : (Nat.card K : ℝ) ^ (s + m) ≤ (A.ncard : ℝ)) :
    exceptionalProjSet K m s A = ∅ := by
  ext U
  simp only [Set.mem_empty_iff_false, iff_false, mem_exceptionalProjSet_iff]
  intro hlt
  have hcard : A.ncard ≤ (Grassmannian.cosetImage (P := V) U A).ncard * Nat.card K ^ m := by
    rw [Grassmannian.ncard_cosetImage_eq]
    have hle := AffineSubspace.ncard_le_ncard_cosetImage_mul_pow U.submodule A
    rwa [U.finrank_submodule] at hle
  have hqpos : (0 : ℝ) < (Nat.card K : ℝ) := natCard_real_pos (K := K)
  have hqm_pos : (0 : ℝ) < (Nat.card K : ℝ) ^ (m : ℝ) := Real.rpow_pos_of_pos hqpos m
  have hmul : ((Grassmannian.cosetImage (P := V) U A).ncard : ℝ) *
      (Nat.card K : ℝ) ^ (m : ℝ) < (Nat.card K : ℝ) ^ s * (Nat.card K : ℝ) ^ (m : ℝ) :=
    mul_lt_mul_of_pos_right hlt hqm_pos
  have hcast : (A.ncard : ℝ) ≤
      ((Grassmannian.cosetImage (P := V) U A).ncard : ℝ) * (Nat.card K : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hcard
  have hltA : (A.ncard : ℝ) < (Nat.card K : ℝ) ^ (s + m) := by
    rw [Real.rpow_add hqpos]
    exact hcast.trans_lt hmul
  exact (lt_of_le_of_lt hA hltA).false

end ExceptionalProjFinite

end ExceptionalProjSetSection

section Witnesses

/-- Positive Furstenberg witness over $\mathbb{F}_2$: the full plane $\mathbb{F}_2^2$ is a
$(1, 2; 1; 1)$-affine Furstenberg set. -/
theorem isAffineFurstenbergSet_univ_zmod_two :
    IsAffineFurstenbergSet (ZMod 2) 1 1 2 1 (Set.univ : Set (Fin 2 → ZMod 2)) :=
  isAffineFurstenbergSet_univ (by rw [Module.finrank_fin_fun]; decide)
    (by norm_num) (by rw [Module.finrank_fin_fun]; norm_num)

/-- Negative Furstenberg witness over $\mathbb{F}_2$: a singleton `{0} ⊆ Fin 2 → ZMod 2` cannot be
a $(1, 0; 1; 3/4)$-affine Furstenberg set because every slice requires at least
$(3 / 4) \cdot 2^1 = 3 / 2 > 1$ points. -/
theorem not_isAffineFurstenbergSet_singleton_zmod_two :
    ¬ IsAffineFurstenbergSet (ZMod 2) 1 1 0 (3 / 4) ({0} : Set (Fin 2 → ZMod 2)) := by
  intro h
  have hge := h.ncard_ge_of_s_nonneg
  rw [Set.ncard_singleton, Nat.card_eq_fintype_card, ZMod.card] at hge
  norm_num at hge

/-- Positive exceptional-set witness over $\mathbb{F}_2$: for `s = 3 / 2`, every line direction in
`Fin 2 → ZMod 2` lies in `exceptionalProjSet (ZMod 2) 1 (3 / 2) Set.univ`, which has cardinality
$3$. -/
theorem exceptionalProjSet_univ_zmod_two_eq_univ :
    exceptionalProjSet (ZMod 2) 1 (3 / 2) (Set.univ : Set (Fin 2 → ZMod 2)) = Set.univ ∧
      (exceptionalProjSet (ZMod 2) 1 (3 / 2) (Set.univ : Set (Fin 2 → ZMod 2))).ncard = 3 := by
  have huniv :
      exceptionalProjSet (ZMod 2) 1 (3 / 2) (Set.univ : Set (Fin 2 → ZMod 2)) = Set.univ := by
    refine exceptionalProjSet_eq_univ_of_codim_lt ?_ Set.univ
    rw [Module.finrank_fin_fun, Nat.card_eq_fintype_card, ZMod.card]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  refine ⟨huniv, ?_⟩
  rw [huniv, Set.ncard_univ, PaperLib.Grassmannian.natCard_eq_qBinom',
    Nat.card_eq_fintype_card, ZMod.card, Module.finrank_fin_fun]
  decide

/-- Type 4 empty-set witness over $\mathbb{F}_2$: for $A = \mathbb{F}_2^2$ and $s = 1$,
`exceptionalProjSet (ZMod 2) 1 1 Set.univ = ∅`. -/
theorem exceptionalProjSet_univ_zmod_two_eq_empty :
    exceptionalProjSet (ZMod 2) 1 1 (Set.univ : Set (Fin 2 → ZMod 2)) = ∅ := by
  refine exceptionalProjSet_eq_empty_of_pow_le_ncard ?_
  rw [Set.ncard_univ, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, ZMod.card]
  norm_num

end Witnesses

end PrimeFieldFurstenberg
