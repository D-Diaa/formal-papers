module

public import PaperLib.NumberTheory.UnitaryShimura.VerschiebungRankCore.HasseModularWeight
public import PaperLib.NumberTheory.UnitaryShimura.VerschiebungRankCore.LegendreWitness
public import PaperLib.NumberTheory.UnitaryShimura.VerschiebungRankCore.OrdinaryReducedness
public import PaperLib.NumberTheory.UnitaryShimura.VerschiebungRankCore.SemilinearMatrix
public import PaperLib.NumberTheory.UnitaryShimura.VerschiebungRankCore.VerschiebungKernel

/-!
# Verschiebung Rank Loci, Katz Modular Weight, and Ordinary Reducedness

Unified module for the characteristic-$p$ Verschiebung rank stratification, Hasse--Witt
determinant divisor theory, unitary PEL signature-$(r, s)$ partial Hasse invariants, and Artinian
modulo-$p^k$ lifting (Igusa 1958, *Proc. Nat. Acad. Sci. U.S.A.* 44, Katz 1973, Springer LNM 350,
Goldring--Koskivirta 2019, *Invent. Math.* 217), synthesizing all five submodules of
`VerschiebungRankLocus`:

1. **Verschiebung corank ($a$-number) and rank-nullity gauge stratification**
   (`verschiebungCorank`, `verschiebungCorank_add_rank`, `verschiebungCorank_verschiebungConj`,
   `verschiebungCorank_eq_zero_iff_det_ne_zero`, `pelRankTwo_four_strata_classification`):
   basis-independent corank invariant $a(A) = r - \mathrm{rank}(A)$ satisfying exact rank-nullity
   $a(A) + \mathrm{rank}(A) = r$ without subtraction truncation, $\mathrm{GL}_r$-gauge invariance
   under both `verschiebungConj` and `frobeniusConj`, vanishing characterization $a(A) = 0 \iff
   \det A \ne 0$ over fields, and complete four-point separation of the rank-$2$ ordinary,
   almost-ordinary, non-superspecial supersingular Jordan, and superspecial loci by the pair
   `(verschiebungCorank A, IsHasseNilpotent p A)`.
2. **Ordinary-locus equivalence theorems over characteristic-$p$ fields**
   (`ordinary_locus_perfect_field_equivalence`, `ordinary_locus_finite_field_equivalence`,
   `ordinary_locus_general_field_equivalence`, `nonordinary_vs_supersingular_dichotomy`):
   unifies `A.det ≠ 0`, injectivity and bijectivity of `verschiebungAddHom p A`, full matrix rank
   `A.rank = r`, vanishing corank `verschiebungCorank A = 0`, nonvanishing iterated Hasse--Witt
   determinant `(iterHasseMatrix p m A).det ≠ 0` ($m \ge 1$), perfection-closure / geometric
   injectivity over arbitrary fields, and universal retraction of `OrdinaryLocusRing A`.
3. **Katz weight-$(p - 1)$, unitary signature-$(r, s)$, and modulo-$p^k$ lifting theorems**
   (`katz_weight_and_unitary_hasse_summary`, `mod_prime_pow_operator_lifting_equiv`,
   `unitary_mod_prime_pow_lifting_equiv`):
   synthesizes Katz weight-$(p - 1)$ and iterated weight-$(p^m - 1)$ equivariance, Tate-boundary
   normalization, Levi $\mathrm{GL}_r \times \mathrm{GL}_s$ partial Hasse multiplicativity,
   contragredient polarization symmetry $A_- = (A_+^T)^{(p^f)}$, and Artinian modulo-$p^k$
   invertibility lifting bridged directly to bijectivity of the mod-$p$ Verschiebung operator.
4. **Universal reducedness, thickened sharpness, and Legendre $p = 3, 5, 7$ instantiation**
   (`universal_hasse_divisor_reducedness_summary`, `legendre_three_five_seven_summary`,
   `legendre_surface_seven_classification`):
   unifies irreducibility, primality, radicality, and coordinate-ring reducedness of
   `universalHasseDet r K` with the Frobenius-thickened counterexample $\mathcal{D}_r^p$ and the
   explicit characteristic-$3$, $5$, and $7$ Deuring--Igusa--Katz Legendre curve and surface
   witnesses.
5. **Universal ordinary open-locus Verschiebung injectivity, reciprocal involution, and sharpness
   atlas** (`universal_ordinary_verschiebung_injective`,
   `universal_hasse_divisor_noninjective_iff`, `legendre_reciprocal_verschiebung_invariance`,
   `fin_two_minor_vanishing_iff_corank`, `inert_unitary_weight_and_corank_synthesis`,
   `verschiebung_rank_locus_sharpness_suite`):
   proves injectivity of the universal Verschiebung operator over the affine ordinary coordinate
   ring $\mathbb{F}_p[X_{i,j}][\mathcal{D}_r^{-1}]$, universal Hasse hypersurface characterization
   of non-injective Verschiebung operators, invariance of Legendre operator bijectivity, corank,
   and Hasse--Witt nilpotence under $\lambda \mapsto \lambda^{-1}$, rank-$2$ minor-vanishing
   characterization of `verschiebungCorank`, inert unitary weight-$(p^2 - 1)$ synthesis, and the
   five-part sharpness atlas across all foundational hypotheses.

## Main declarations

* `NumberTheory.UnitaryShimura.VerschiebungRankLocus.verschiebungCorank`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.verschiebungCorank_add_rank`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.verschiebungCorank_verschiebungConj`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.pelRankTwo_four_strata_classification`
* `NumberTheory.UnitaryShimura.VerschiebungRankLocus.ordinary_locus_perfect_field_equivalence`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.ordinary_locus_finite_field_equivalence`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.ordinary_locus_general_field_equivalence`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.nonordinary_vs_supersingular_dichotomy`
* `NumberTheory.UnitaryShimura.VerschiebungRankLocus.katz_weight_and_unitary_hasse_summary`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.mod_prime_pow_operator_lifting_equiv`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.unitary_mod_prime_pow_lifting_equiv`
* `NumberTheory.UnitaryShimura.VerschiebungRankLocus.universal_hasse_divisor_reducedness_summary`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.legendre_three_five_seven_summary`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.legendre_surface_seven_classification`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.universal_ordinary_verschiebung_injective`,
  `NumberTheory.UnitaryShimura.VerschiebungRankLocus.verschiebung_rank_locus_sharpness_suite`
-/

@[expose] public section

namespace NumberTheory.UnitaryShimura.VerschiebungRankLocus

open Finset Matrix

universe u

/-! ### Part 1: Verschiebung Corank ($a$-Number) and Four-Strata Rank-$2$ Classification -/

section VerschiebungCorank

/-- The *Verschiebung corank* ($a$-number invariants of a framed $r \times r$ Hasse--Witt /
Verschiebung matrix $A \in M_r(R)$), defined as $a(A) := r - \mathrm{rank}(A)$. -/
noncomputable def verschiebungCorank {r : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin r) (Fin r) R) : ℕ :=
  r - A.rank

/-- Definitional unfolding of `verschiebungCorank`. -/
theorem verschiebungCorank_def {r : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin r) (Fin r) R) :
    verschiebungCorank A = r - A.rank := rfl

/-- Over any nontrivial commutative semiring, the zero matrix (superspecial locus) has maximal
Verschiebung corank $r$. -/
@[scoped simp] theorem verschiebungCorank_zero (r : ℕ) {R : Type*} [CommSemiring R] [Nontrivial R] :
    verschiebungCorank (0 : Matrix (Fin r) (Fin r) R) = r := by
  rw [verschiebungCorank, Matrix.rank_zero, Nat.sub_zero]

/-- Over any nontrivial commutative ring, the identity matrix (Tate ordinary boundary) has
Verschiebung corank $0$. -/
@[scoped simp] theorem verschiebungCorank_one (r : ℕ) {R : Type*} [CommRing R] [Nontrivial R] :
    verschiebungCorank (1 : Matrix (Fin r) (Fin r) R) = 0 := by
  rw [verschiebungCorank, Matrix.rank_one, Fintype.card_fin, Nat.sub_self]

/-- Exact rank-nullity conservation $a(A) + \mathrm{rank}(A) = r$ over any nontrivial commutative
ring $R$ (certifying that `r - A.rank` never underflows). -/
theorem verschiebungCorank_add_rank {r : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (A : Matrix (Fin r) (Fin r) R) :
    verschiebungCorank A + A.rank = r :=
  Nat.sub_add_cancel (Matrix.rank_le_width A)

/-- Upper bound `verschiebungCorank A ≤ r` for all $A \in M_r(R)$. -/
theorem verschiebungCorank_le {r : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin r) (Fin r) R) :
    verschiebungCorank A ≤ r :=
  Nat.sub_le r A.rank

/-- **Gauge Invariance of Verschiebung Corank ($a$-Number)**:
over any characteristic-$p$ commutative ring $R$, `verschiebungCorank` is strictly invariant under
$\mathrm{GL}_r(R)$ Verschiebung base-change. -/
@[scoped simp]
theorem verschiebungCorank_verschiebungConj (p : ℕ) [Fact p.Prime] {r : ℕ} {R : Type*}
    [CommRing R] [CharP R p] (g : Matrix.GeneralLinearGroup (Fin r) R)
    (A : Matrix (Fin r) (Fin r) R) :
    verschiebungCorank (verschiebungConj p g A) = verschiebungCorank A := by
  rw [verschiebungCorank, rank_verschiebungConj, verschiebungCorank]

/-- Gauge invariance of `verschiebungCorank` under the dual Frobenius base-change `frobeniusConj`.
-/
@[scoped simp] theorem verschiebungCorank_frobeniusConj (p : ℕ) [Fact p.Prime] {r : ℕ} {R : Type*}
    [CommRing R] [CharP R p] (g : Matrix.GeneralLinearGroup (Fin r) R)
    (B : Matrix (Fin r) (Fin r) R) :
    verschiebungCorank (frobeniusConj p g B) = verschiebungCorank B := by
  rw [verschiebungCorank, rank_frobeniusConj, verschiebungCorank]

/-- Over any field $K$, `verschiebungCorank A = 0` holds if and only if $A.\det \ne 0$
(ordinariness = vanishing $a$-number). -/
theorem verschiebungCorank_eq_zero_iff_det_ne_zero {r : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin r) (Fin r) K) :
    verschiebungCorank A = 0 ↔ A.det ≠ 0 := by
  have hle : A.rank ≤ r := Matrix.rank_le_width A
  have hiff : r - A.rank = 0 ↔ A.rank = r := by omega
  rw [verschiebungCorank, hiff]
  simpa using rank_eq_card_iff_det_ne_zero A

/-- Over any field $K$, the non-ordinary locus $A.\det = 0$ is characterized by positive
Verschiebung corank $a(A) \ge 1$. -/
theorem verschiebungCorank_pos_iff_det_eq_zero {r : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin r) (Fin r) K) :
    0 < verschiebungCorank A ↔ A.det = 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, verschiebungCorank_eq_zero_iff_det_ne_zero, not_not]

/-- Diagonal formula for `verschiebungCorank`: over a field $K$, the corank of $\mathrm{diag}(d)$
equals the number of vanishing diagonal entries. -/
theorem verschiebungCorank_diagonal {r : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (d : Fin r → K) :
    verschiebungCorank (Matrix.diagonal d) = Fintype.card {i : Fin r // d i = 0} := by
  rw [verschiebungCorank, Matrix.rank_diagonal]
  have hsum := Fintype.card_subtype_compl (fun i : Fin r ↦ d i = 0)
  have hle : Fintype.card {i : Fin r // d i = 0} ≤ r := by
    simpa using Fintype.card_subtype_le (fun i : Fin r ↦ d i = 0)
  have hne : Fintype.card {i : Fin r // ¬ d i = 0} = Fintype.card {i : Fin r // d i ≠ 0} := rfl
  rw [← hne, hsum, Fintype.card_fin]
  omega

/-- **Complete Four-Point Rank-$2$ Dieudonn\'e / Ekedahl--Oort Strata Classification**:
over $\mathbb{Z}/p\mathbb{Z}$ for every prime $p$, the joint invariant
`(verschiebungCorank A, IsHasseNilpotent p A)` takes all four distinct values on
1. `pelRankTwoOrdinaryMatrix p` ($I_2$): corank $0$, `¬ IsHasseNilpotent` (ordinary),
2. `pelRankTwoAlmostOrdMatrix p` ($\mathrm{diag}(1, 0)$): corank $1$, `¬ IsHasseNilpotent`
   (almost-ordinary, $p$-rank $1$),
3. `nilpotentJordanTwo (ZMod p)`: corank $1$, `IsHasseNilpotent` at $m = 2$ (non-superspecial
   supersingular, $a = 1$),
4. `pelRankTwoSuperspecialMatrix p` ($0_2$): corank $2$, `IsHasseNilpotent` at $m = 1$
   (superspecial, $a = 2$). -/
theorem pelRankTwo_four_strata_classification (p : ℕ) [Fact p.Prime] :
    (verschiebungCorank (pelRankTwoOrdinaryMatrix p) = 0 ∧
        ¬ IsHasseNilpotent p (pelRankTwoOrdinaryMatrix p)) ∧
      (verschiebungCorank (pelRankTwoAlmostOrdMatrix p) = 1 ∧
        ¬ IsHasseNilpotent p (pelRankTwoAlmostOrdMatrix p)) ∧
      (verschiebungCorank (nilpotentJordanTwo (ZMod p)) = 1 ∧
        IsHasseNilpotent p (nilpotentJordanTwo (ZMod p))) ∧
      (verschiebungCorank (pelRankTwoSuperspecialMatrix p) = 2 ∧
        IsHasseNilpotent p (pelRankTwoSuperspecialMatrix p)) := by
  have hord_eq : pelRankTwoOrdinaryMatrix p = 1 := by
    rw [← legendreProductMatrix_zero_zero, legendreProductMatrix_eq_diagonal]
    ext i j
    fin_cases i
    · fin_cases j
      · simp
      · simp
    · fin_cases j
      · simp
      · simp
  have hss_eq : pelRankTwoSuperspecialMatrix p = 0 := by
    ext i j
    have h1 := (pelRankTwoSuperspecialMatrix_properties p).2.2.2 1
      ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩
      ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩
    rw [verschiebungConj_one, Matrix.det_fin_one] at h1
    exact h1
  refine ⟨⟨?_, ?_⟩, ⟨?_, (not_isHasseNilpotent_almostOrd p).2.2⟩,
    ⟨?_, isHasseNilpotent_nilpotentJordanTwo p⟩, ⟨?_, ?_⟩⟩
  · rw [hord_eq, verschiebungCorank_one]
  · rw [hord_eq]
    exact not_isHasseNilpotent_one p
  · rw [verschiebungCorank, (not_isHasseNilpotent_almostOrd p).1]
  · rw [verschiebungCorank, (nilpotentJordanTwo_strict_supersingular_separation p).2.2.2.2.1]
  · rw [hss_eq, verschiebungCorank_zero]
  · rw [hss_eq]
    exact isHasseNilpotent_zero p

end VerschiebungCorank

/-! ### Part 2: Ordinary-Locus Equivalence Theorems over Characteristic-$p$ Fields -/

section OrdinaryEquivalence

/-- **Ordinary-Locus Equivalence over a Perfect Characteristic-$p$ Field**:
over any perfect field $K$ of prime characteristic $p$, for every $r \in \mathbb{N}$,
$m \ge 1$, $g \in \mathrm{GL}_r(K)$, and $A \in M_r(K)$, nonvanishing of the Hasse invariant
`A.det ≠ 0` is simultaneously equivalent to:
1. injectivity of the Frobenius-semilinear Verschiebung operator `verschiebungAddHom p A`,
2. bijectivity of `verschiebungAddHom p A`,
3. full matrix rank `(verschiebungConj p g A).rank = r` (equivalently `verschiebungCorank A = 0`),
4. nonvanishing of the $m$-step iterated Hasse--Witt determinant `(iterHasseMatrix p m A).det ≠ 0`,
5. existence of a $K$-algebra retraction `OrdinaryLocusRing A →+* K`. -/
theorem ordinary_locus_perfect_field_equivalence (p : ℕ) [Fact p.Prime] {r m : ℕ} (hm : 1 ≤ m)
    {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
    (g : Matrix.GeneralLinearGroup (Fin r) K) (A : Matrix (Fin r) (Fin r) K) :
    (A.det ≠ 0 ↔ Function.Injective (verschiebungAddHom p A)) ∧
      (A.det ≠ 0 ↔ Function.Bijective (verschiebungAddHom p A)) ∧
      (A.det ≠ 0 ↔ (verschiebungConj p g A).rank = r) ∧
      (A.det ≠ 0 ↔ verschiebungCorank A = 0) ∧
      (A.det ≠ 0 ↔ (iterHasseMatrix p m A).det ≠ 0) ∧
      (A.det ≠ 0 ↔ ∃ ψ : OrdinaryLocusRing A →+* K,
        ψ.comp (algebraMap K (OrdinaryLocusRing A)) = RingHom.id K) := by
  refine ⟨(injective_verschiebungAddHom_iff_det_ne_zero p A).symm,
    (bijective_verschiebungAddHom_iff_det_ne_zero_of_perfect p A).symm,
    (rank_verschiebungConj_fin_eq_iff_det_ne_zero p g A).symm,
    (verschiebungCorank_eq_zero_iff_det_ne_zero A).symm, ?_, ?_⟩
  · rw [← isUnit_iff_ne_zero, ← isUnit_iff_ne_zero]
    exact (isUnit_iterHasseMatrix_det_iff p hm A).symm
  · rw [exists_ordinaryLift_iff_isUnit_det A (RingHom.id K), RingHom.id_apply, isUnit_iff_ne_zero]

/-- **Ordinary-Locus Equivalence over a Finite Field**:
over any finite field $K$ of prime characteristic $p$ (with no auxiliary `[PerfectRing]`
assumption), ordinariness `A.det ≠ 0` is equivalent to bijectivity of `verschiebungAddHom p A`,
full matrix rank `A.rank = r`, `(iterHasseMatrix p m A).det ≠ 0` ($m \ge 1$), non-emptiness
`Nontrivial (OrdinaryLocusRing A)`, and existence of an `OrdinaryLocusRing A →+* K` retraction. -/
theorem ordinary_locus_finite_field_equivalence (p : ℕ) [Fact p.Prime] {r m : ℕ} (hm : 1 ≤ m)
    {K : Type*} [Field K] [CharP K p] [Finite K] (A : Matrix (Fin r) (Fin r) K) :
    (A.det ≠ 0 ↔ Function.Injective (verschiebungAddHom p A)) ∧
      (A.det ≠ 0 ↔ Function.Bijective (verschiebungAddHom p A)) ∧
      (A.det ≠ 0 ↔ A.rank = r) ∧
      (A.det ≠ 0 ↔ (iterHasseMatrix p m A).det ≠ 0) ∧
      (A.det ≠ 0 ↔ Nontrivial (OrdinaryLocusRing A)) ∧
      (A.det ≠ 0 ↔ ∃ ψ : OrdinaryLocusRing A →+* K,
        ψ.comp (algebraMap K (OrdinaryLocusRing A)) = RingHom.id K) := by
  have hperf := ordinary_locus_perfect_field_equivalence p hm 1 A
  rw [verschiebungConj_one] at hperf
  refine ⟨hperf.1, hperf.2.1, hperf.2.2.1, hperf.2.2.2.2.1, ?_, hperf.2.2.2.2.2⟩
  rw [← not_subsingleton_iff_nontrivial, subsingleton_localizationAway_det_iff, mem_nilradical]
  constructor
  · rintro hne ⟨k, hk⟩
    exact hne (eq_zero_of_pow_eq_zero hk)
  · intro hnot hz
    exact hnot ⟨1, by rw [hz, pow_one]⟩

/-- **Ordinary-Locus Equivalence over an Arbitrary Characteristic-$p$ Field**:
over *any* (possibly imperfect) field $K$ of prime characteristic $p$, `A.det ≠ 0` is
equivalent to `A.rank = r`, `(iterHasseMatrix p m A).det ≠ 0` ($m \ge 1$), injectivity of
`verschiebungAddHom` over `PerfectClosure K p`, universal injectivity over all characteristic-$p$
field extensions $L / K$, and existence of an `OrdinaryLocusRing A →+* K` retraction. -/
theorem ordinary_locus_general_field_equivalence (p : ℕ) [Fact p.Prime] {r m : ℕ} (hm : 1 ≤ m)
    {K : Type u} [Field K] [CharP K p] (A : Matrix (Fin r) (Fin r) K) :
    (A.det ≠ 0 ↔ A.rank = r) ∧
      (A.det ≠ 0 ↔ verschiebungCorank A = 0) ∧
      (A.det ≠ 0 ↔ (iterHasseMatrix p m A).det ≠ 0) ∧
      (A.det ≠ 0 ↔
        Function.Injective (verschiebungAddHom p (A.map (PerfectClosure.of K p)))) ∧
      (A.det ≠ 0 ↔ ∀ (L : Type u) [Field L] [CharP L p] [Algebra K L],
        Function.Injective (verschiebungAddHom p (A.map (algebraMap K L)))) ∧
      (A.det ≠ 0 ↔ ∃ ψ : OrdinaryLocusRing A →+* K,
        ψ.comp (algebraMap K (OrdinaryLocusRing A)) = RingHom.id K) := by
  refine ⟨?_, (verschiebungCorank_eq_zero_iff_det_ne_zero A).symm, ?_,
    (injective_verschiebung_perfectClosure_iff p A).symm,
    (forall_extension_injective_verschiebungAddHom_iff_det_ne_zero p A).symm, ?_⟩
  · simpa using (rank_eq_card_iff_det_ne_zero A).symm
  · rw [← isUnit_iff_ne_zero, ← isUnit_iff_ne_zero]
    exact (isUnit_iterHasseMatrix_det_iff p hm A).symm
  · rw [exists_ordinaryLift_iff_isUnit_det A (RingHom.id K), RingHom.id_apply, isUnit_iff_ne_zero]

/-- Complementary Non-Ordinary vs Formal-Supersingular Dichotomy over a Perfect Field:
non-ordinariness `A.det = 0` is equivalent to nontrivial kernel `¬ Injective (verschiebungAddHom p
A)`, positive corank `0 < verschiebungCorank A`, and empty ordinary locus
`Subsingleton (OrdinaryLocusRing A)`, and for $r \ge 1$ strictly contains `IsHasseNilpotent p A`
(with equality at $r = 1$ and strict containment at $r = 2$). -/
theorem nonordinary_vs_supersingular_dichotomy (p : ℕ) [Fact p.Prime] {r : ℕ} (hr : 1 ≤ r)
    {K : Type*} [Field K] [CharP K p] [PerfectRing K p] (A : Matrix (Fin r) (Fin r) K) :
    (A.det = 0 ↔ ¬ Function.Injective (verschiebungAddHom p A)) ∧
      (A.det = 0 ↔ 0 < verschiebungCorank A) ∧
      (A.det = 0 ↔ Subsingleton (OrdinaryLocusRing A)) ∧
      (IsHasseNilpotent p A → A.det = 0) ∧
      (∀ B : Matrix (Fin 1) (Fin 1) K, B.det = 0 ↔ IsHasseNilpotent p B) ∧
      ((pelRankTwoAlmostOrdMatrix p).det = 0 ∧
        ¬ IsHasseNilpotent p (pelRankTwoAlmostOrdMatrix p)) := by
  have hne_fin : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  refine ⟨?_, (verschiebungCorank_pos_iff_det_eq_zero A).symm, ?_, ?_, ?_, ?_⟩
  · rw [injective_verschiebungAddHom_iff_det_ne_zero, not_not]
  · rw [subsingleton_localizationAway_det_iff, mem_nilradical]
    exact ⟨fun hz ↦ ⟨1, by rw [hz, pow_one]⟩, fun ⟨n, hn⟩ ↦ eq_zero_of_pow_eq_zero hn⟩
  · intro hnil
    have hnu := not_isUnit_det_of_isHasseNilpotent p hnil
    rwa [isUnit_iff_ne_zero, not_not] at hnu
  · intro B
    exact (isHasseNilpotent_fin_one_iff_det_eq_zero p B).symm
  · refine ⟨?_, (not_isHasseNilpotent_almostOrd p).2.2⟩
    have hnu := (not_isHasseNilpotent_almostOrd p).2.1
    rwa [isUnit_iff_ne_zero, not_not] at hnu

end OrdinaryEquivalence

/-! ### Part 3: Katz Weight-$(p - 1)$, Unitary Signature $(r, s)$ & Modulo-$p^k$ Lifting -/

section KatzUnitaryLifting

/-- **Katz Weight-$(p - 1)$ and Unitary Signature-$(r, s)$ Partial Hasse Theorem**
(Katz 1973, LNM 350, Goldring--Koskivirta 2019, *Invent. Math.* 217):
over any commutative ring $R$ of prime characteristic $p$:
1. $A \mapsto \det A$ has Katz weight $p - 1$ with Tate normalization $\det(I_r) = 1$, and
   $A \mapsto \det(A^{[m]})$ has weight $p^m - 1$,
2. in unitary signature $(r, s)$, $h_{\mathrm{tot}}(A_+, A_-) = h_+(A_+) h_-(A_-)$ transforms with
   Levi bidegree $((p - 1), (p - 1))$ under $\mathrm{GL}_r(R) \times \mathrm{GL}_s(R)$,
3. total unitary ordinariness equals the intersection of both partial ordinary loci,
4. under contragredient Frobenius pairing $A_- = (A_+^T)^{(p^f)}$, the single partial Hasse
   invariant $h_+(A_+)$ controls $h_{\mathrm{tot}}$ via $h_{\mathrm{tot}} = h_+(A_+)^{p^f + 1}$. -/
theorem katz_weight_and_unitary_hasse_summary (p : ℕ) [Fact p.Prime] (r s m f : ℕ)
    {R : Type*} [CommRing R] [CharP R p]
    (gplus : Matrix.GeneralLinearGroup (Fin r) R)
    (gminus : Matrix.GeneralLinearGroup (Fin s) R)
    (Aplus : Matrix (Fin r) (Fin r) R) (Aminus : Matrix (Fin s) (Fin s) R) :
    IsVerschiebungWeightForm p (p - 1) (fun A : Matrix (Fin r) (Fin r) R ↦ A.det) ∧
      IsVerschiebungWeightForm p (p ^ m - 1)
        (fun A : Matrix (Fin r) (Fin r) R ↦ (iterHasseMatrix p m A).det) ∧
      (1 : Matrix (Fin r) (Fin r) R).det = 1 ∧
      unitaryTotalHasseInv Aplus Aminus = plusHasseInv Aplus * minusHasseInv Aminus ∧
      unitaryTotalHasseInv (verschiebungConj p gplus Aplus) (verschiebungConj p gminus Aminus) =
        gplus.val.det ^ (p - 1) * gminus.val.det ^ (p - 1) *
          unitaryTotalHasseInv Aplus Aminus ∧
      (IsUnit (unitaryTotalHasseInv Aplus Aminus) ↔
        IsUnit (plusHasseInv Aplus) ∧ IsUnit (minusHasseInv Aminus)) ∧
      (IsUnit (unitaryTotalHasseInv Aplus (iterFrobMatrix p f Aplusᵀ)) ↔
        IsUnit (plusHasseInv Aplus)) :=
  ⟨isVerschiebungWeightForm_det p,
    isVerschiebungWeightForm_iterHasseDet p m,
    det_tateIdentityMatrix,
    unitaryTotalHasseInv_eq_mul Aplus Aminus,
    unitaryTotalHasseInv_verschiebungConj p gplus gminus Aplus Aminus,
    isUnit_unitaryTotalHasseInv_iff Aplus Aminus,
    isUnit_unitaryTotalHasse_conj_iff p f Aplus⟩

/-- **Modulo-$p^k$ Artinian Operator & Determinant Lifting**:
for every prime $p$, $1 \le k \le \ell$, and $\tilde{A} \in M_r(\mathbb{Z}/p^\ell\mathbb{Z})$,
invertibility of $\tilde{A}$ modulo $p^\ell$ is simultaneously equivalent to:
1. invertibility of its intermediate reduction modulo $p^k$,
2. nonvanishing of its mod-$p$ Hasse determinant,
3. bijectivity of its mod-$p$ Frobenius-semilinear Verschiebung operator on
   $(\mathbb{Z}/p\mathbb{Z})^r$,
4. vanishing mod-$p$ Verschiebung corank `verschiebungCorank = 0`,
5. non-emptiness `Nontrivial (OrdinaryLocusRing Atilde)`. -/
theorem mod_prime_pow_operator_lifting_equiv (p : ℕ) [Fact p.Prime] {k l : ℕ}
    (hk : 1 ≤ k) (hkl : k ≤ l) {r : ℕ} (Atilde : Matrix (Fin r) (Fin r) (ZMod (p ^ l))) :
    (IsUnit Atilde ↔ IsUnit (Atilde.map (zmodPrimePowTowerHom p hkl))) ∧
      (IsUnit Atilde ↔
        (Atilde.map (zmodPrimePowToPrimeHom p (le_trans hk hkl))).det ≠ 0) ∧
      (IsUnit Atilde ↔ Function.Bijective
        (verschiebungAddHom p (Atilde.map (zmodPrimePowToPrimeHom p (le_trans hk hkl))))) ∧
      (IsUnit Atilde ↔
        verschiebungCorank (Atilde.map (zmodPrimePowToPrimeHom p (le_trans hk hkl))) = 0) ∧
      (IsUnit Atilde ↔ Nontrivial (OrdinaryLocusRing Atilde)) := by
  set h1l : 1 ≤ l := le_trans hk hkl
  set Abar : Matrix (Fin r) (Fin r) (ZMod p) := Atilde.map (zmodPrimePowToPrimeHom p h1l)
  have hdet_iff : IsUnit Atilde ↔ Abar.det ≠ 0 :=
    (map_zmodPrimePowToPrimeHom_det_ne_zero_iff_isUnit p h1l Atilde).symm
  refine ⟨(isUnit_map_zmodPrimePowTowerHom_iff p hk hkl Atilde).symm, hdet_iff, ?_, ?_, ?_⟩
  · rw [hdet_iff, bijective_verschiebungAddHom_iff_det_ne_zero]
  · rw [hdet_iff, verschiebungCorank_eq_zero_iff_det_ne_zero]
  · rw [hdet_iff, ← not_subsingleton_iff_nontrivial,
      ← subsingleton_ordinaryLocus_map_iff
        (fun _ hx ↦ isNilpotent_of_zmodPrimePowToPrimeHom_eq_zero p h1l hx) Atilde,
      subsingleton_localizationAway_det_iff, mem_nilradical]
    constructor
    · rintro hne ⟨m, hm⟩
      exact hne (eq_zero_of_pow_eq_zero hm)
    · intro hnot hz
      exact hnot ⟨1, by rw [hz, pow_one]⟩

/-- **Headline Theorem 2C (Unitary Signature-$(r, s)$ Modulo-$p^k$ Artinian Lifting)**:
for $k \ge 1$ and lifted signature-$(r, s)$ blocks $\tilde{A}_+ \in M_r(\mathbb{Z}/p^k\mathbb{Z})$
and $\tilde{A}_- \in M_s(\mathbb{Z}/p^k\mathbb{Z})$, the split unitary Verschiebung matrix is
invertible over $\mathbb{Z}/p^k\mathbb{Z}$ if and only if *both* mod-$p$ partial Verschiebung
operators $V_{\tilde{A}_+ \bmod p}$ and $V_{\tilde{A}_- \bmod p}$ are bijective! -/
theorem unitary_mod_prime_pow_lifting_equiv (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    {r s : ℕ} (Aplus : Matrix (Fin r) (Fin r) (ZMod (p ^ k)))
    (Aminus : Matrix (Fin s) (Fin s) (ZMod (p ^ k))) :
    (IsUnit (unitarySplitMatrix Aplus Aminus) ↔
        IsUnit Aplus ∧ IsUnit Aminus) ∧
      (IsUnit (unitarySplitMatrix Aplus Aminus) ↔
        plusHasseInv (Aplus.map (zmodPrimePowToPrimeHom p hk)) ≠ 0 ∧
          minusHasseInv (Aminus.map (zmodPrimePowToPrimeHom p hk)) ≠ 0) ∧
      (IsUnit (unitarySplitMatrix Aplus Aminus) ↔
        Function.Bijective
            (verschiebungAddHom p (Aplus.map (zmodPrimePowToPrimeHom p hk))) ∧
          Function.Bijective
            (verschiebungAddHom p (Aminus.map (zmodPrimePowToPrimeHom p hk)))) := by
  have hsplit := unitarySplit_zmodPrimePow_isUnit_iff p hk Aplus Aminus
  refine ⟨?_, hsplit, ?_⟩
  · rw [hsplit, plusHasseInv_def, minusHasseInv_def,
      map_zmodPrimePowToPrimeHom_det_ne_zero_iff_isUnit,
      map_zmodPrimePowToPrimeHom_det_ne_zero_iff_isUnit]
  · rw [hsplit, plusHasseInv_def, minusHasseInv_def,
      bijective_verschiebungAddHom_iff_det_ne_zero,
      bijective_verschiebungAddHom_iff_det_ne_zero]

end KatzUnitaryLifting

/-! ### Part 4: Universal Reducedness, Thickened Sharpness & Legendre $p = 3, 5, 7$ -/

section ReducednessAndLegendre

/-- **Universal Hasse Divisor Reducedness vs Frobenius-Thickened Non-Reducedness**:
for every rank $r \ge 1$, prime $p$, and characteristic-$p$ field extension
$K$ of $\mathbb{Z}/p\mathbb{Z}$:
1. `universalHasseDet r K` is irreducible of total degree $r$ and generates a prime, radical ideal
   with integral-domain quotient $K[X_{i,j}] / (\mathcal{D}_r)$,
2. $(\mathbb{Z}/p\mathbb{Z})[X_{i,j}] / (\mathcal{D}_r)$ is scheme-theoretically reduced,
3. the Frobenius-thickened polynomial $\mathcal{D}_r^p$ cuts out the **exact same** set-theoretic
   zero locus on $K^{r \times r}$ (computing $\det(A^{(p)})$), yet
   $(\mathbb{Z}/p\mathbb{Z})[X_{i,j}] / (\mathcal{D}_r^p)$ is **not** reduced! -/
theorem universal_hasse_divisor_reducedness_summary {r p : ℕ} (hr : 1 ≤ r) [Fact p.Prime]
    (K : Type*) [Field K] [Algebra (ZMod p) K] :
    Irreducible (universalHasseDet r K) ∧
      (universalHasseDet r K).totalDegree = r ∧
      (Ideal.span {universalHasseDet r K}).IsPrime ∧
      IsDomain (MvPolynomial (Fin r × Fin r) K ⧸ Ideal.span {universalHasseDet r K}) ∧
      IsReduced (MvPolynomial (Fin r × Fin r) (ZMod p) ⧸
        Ideal.span {universalHasseDet r (ZMod p)}) ∧
      {x : Fin r × Fin r → K |
          MvPolynomial.aeval x ((universalHasseDet r (ZMod p)) ^ p) = 0} =
        {x : Fin r × Fin r → K |
          MvPolynomial.aeval x (universalHasseDet r (ZMod p)) = 0} ∧
      ¬ IsReduced (MvPolynomial (Fin r × Fin r) (ZMod p) ⧸
        Ideal.span {(universalHasseDet r (ZMod p)) ^ p}) := by
  have hsharp := scheme_sharpness_thickened_hasse_divisor (p := p) hr K
  exact ⟨irreducible_universalHasseDet hr K,
    totalDegree_universalHasseDet r K,
    isPrime_span_universalHasseDet hr K,
    isDomain_quotient_universalHasseDet hr K,
    hsharp.2.2.1,
    hsharp.1,
    hsharp.2.2.2⟩

/-- **Deuring--Igusa--Katz Legendre Polynomial Identities at $p = 3, 5, 7$**:
explicit closed forms, separability, prime-field irreducibility vs quadratic
splitting at $p = 5$, and complete cubic splitting at $p = 7$. -/
theorem legendre_three_five_seven_summary :
    legendreHassePoly 3 = 1 + Polynomial.X ∧
      (legendreHassePoly 3).Separable ∧
      legendreHassePoly 5 = 1 + 4 * Polynomial.X + Polynomial.X ^ 2 ∧
      Irreducible (legendreHassePoly 5) ∧
      (legendreHassePoly 5).Separable ∧
      (Polynomial.aeval fq25SupersingularPlus (legendreHassePoly 5) = 0 ∧
        Polynomial.aeval fq25SupersingularMinus (legendreHassePoly 5) = 0) ∧
      (legendreHassePoly 7 =
          (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) ∧
        (legendreHassePoly 7).Separable) :=
  ⟨legendreHassePoly_three,
    separable_legendreHassePoly_three,
    legendreHassePoly_five,
    irreducible_legendreHassePoly_five,
    separable_legendreHassePoly_five,
    ⟨fq25_supersingular_roots_legendreHassePoly_five.1,
      fq25_supersingular_roots_legendreHassePoly_five.2.1⟩,
    ⟨legendreHassePoly_seven_factor_quad, separable_legendreHassePoly_seven⟩⟩

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- **Headline Theorem 3C (Complete Characteristic-$7$ Legendre Product Surface Synthesis)**:
smooth Legendre product surfaces $E_{\lambda_1} \times E_{\lambda_2}$ over $\mathbb{Z}/7\mathbb{Z}$
simultaneously realize all three diagonal Verschiebung corank strata (`0`, `1`, `2`), ordinary
localization dichotomy, Verschiebung operator bijectivity vs Hasse--Witt nilpotence, and unitary
partial Hasse factorization. -/
theorem legendre_surface_seven_classification :
    (verschiebungCorank (legendreProductMatrix 7 (3 : ZMod 7) 5) = 0 ∧
        Function.Bijective (verschiebungAddHom 7 (legendreProductMatrix 7 (3 : ZMod 7) 5)) ∧
        Nontrivial (OrdinaryLocusRing (legendreProductMatrix 7 (3 : ZMod 7) 5))) ∧
      (verschiebungCorank (legendreProductMatrix 7 (3 : ZMod 7) 6) = 1 ∧
        ¬ Function.Bijective (verschiebungAddHom 7 (legendreProductMatrix 7 (3 : ZMod 7) 6)) ∧
        ¬ IsHasseNilpotent 7 (legendreProductMatrix 7 (3 : ZMod 7) 6) ∧
        Subsingleton (OrdinaryLocusRing (legendreProductMatrix 7 (3 : ZMod 7) 6))) ∧
      (verschiebungCorank (legendreProductMatrix 7 (6 : ZMod 7) 6) = 2 ∧
        IsHasseNilpotent 7 (legendreProductMatrix 7 (6 : ZMod 7) 6) ∧
        unitaryTotalHasseInv (legendreHasseMatrix 7 (3 : ZMod 7))
          (legendreHasseMatrix 7 (5 : ZMod 7)) = 5) := by
  have hop := legendreSeven_verschiebungOperator_strata
  have hsurf := legendreSurfaceSeven_three_strata
  refine ⟨⟨?_, hop.1, hsurf.2.1⟩,
    ⟨?_, hop.2.2.1, hop.2.2.2.1, hsurf.2.2.2.2.1⟩,
    ⟨?_, hop.2.2.2.2.2.1, ?_⟩⟩
  · rw [verschiebungCorank, hop.2.1]
  · rw [verschiebungCorank, hop.2.2.2.2.1]
  · rw [verschiebungCorank, hop.2.2.2.2.2.2]
  · exact legendreSeven_unitary_signature_hasse.1

end ReducednessAndLegendre

/-! ### Part 5: Universal Ordinary Open-Locus Operator Injectivity, Reciprocal Involution, and
Sharpness Atlas -/

section UniversalOrdinaryAndSharpnessAtlas

/-- Local characteristic-$p$ instance on `MvPolynomial σ R` inherited from `CharP R p`. -/
local instance instCharPMvPolynomial {p : ℕ} {σ R : Type*} [CommRing R] [CharP R p] :
    CharP (MvPolynomial σ R) p :=
  (RingHom.charP_iff MvPolynomial.C (MvPolynomial.C_injective σ R) p).mp inferInstance

/-- Local characteristic-$p$ instance on the universal ordinary coordinate ring
`OrdinaryLocusRing (universalMatrix r (ZMod p))` over $\mathbb{Z}/p\mathbb{Z}$. -/
local instance instCharPOrdinaryLocusUniversal {p : ℕ} [Fact p.Prime] {r : ℕ} :
    CharP (OrdinaryLocusRing (universalMatrix r (ZMod p))) p := by
  have hdomain : IsDomain (OrdinaryLocusRing (universalMatrix r (ZMod p))) := by
    change IsDomain (Localization.Away (universalMatrix r (ZMod p)).det)
    rw [← universalHasseDet_eq_det_universalMatrix]
    exact isDomain_localizationAway_universalHasseDet r (ZMod p)
  have hinj : Function.Injective
      (algebraMap (ZMod p) (OrdinaryLocusRing (universalMatrix r (ZMod p)))) :=
    RingHom.injective _
  exact (RingHom.charP_iff
    (algebraMap (ZMod p) (OrdinaryLocusRing (universalMatrix r (ZMod p)))) hinj p).mp
    inferInstance

/-- **Universal Ordinary Open-Locus Verschiebung Injectivity**:
over the affine ordinary open coordinate ring
$\mathbb{F}_p[X_{i,j}][\mathcal{D}_r^{-1}] = \mathrm{OrdinaryLocusRing}(\mathbf{X}^{(r)})$, the
coordinate ring is an integral domain of characteristic $p$, the base-changed universal Hasse--Witt
matrix has unit determinant, and its Frobenius-semilinear Verschiebung operator is globally
**injective**. -/
theorem universal_ordinary_verschiebung_injective (p : ℕ) [Fact p.Prime] (r : ℕ) :
    IsDomain (OrdinaryLocusRing (universalMatrix r (ZMod p))) ∧
      IsUnit ((universalMatrix r (ZMod p)).map
        (algebraMap (MvPolynomial (Fin r × Fin r) (ZMod p))
          (OrdinaryLocusRing (universalMatrix r (ZMod p))))).det ∧
      Function.Injective (verschiebungAddHom p
        ((universalMatrix r (ZMod p)).map
          (algebraMap (MvPolynomial (Fin r × Fin r) (ZMod p))
            (OrdinaryLocusRing (universalMatrix r (ZMod p)))))) := by
  have hdom : IsDomain (OrdinaryLocusRing (universalMatrix r (ZMod p))) := by
    change IsDomain (Localization.Away (universalMatrix r (ZMod p)).det)
    rw [← universalHasseDet_eq_det_universalMatrix]
    exact isDomain_localizationAway_universalHasseDet r (ZMod p)
  have hu : IsUnit ((universalMatrix r (ZMod p)).map
      (algebraMap (MvPolynomial (Fin r × Fin r) (ZMod p))
        (OrdinaryLocusRing (universalMatrix r (ZMod p))))).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact isUnit_map_ordinaryLocus (universalMatrix r (ZMod p))
  exact ⟨hdom, hu, injective_verschiebungAddHom_of_isUnit_det p hu⟩

/-- **Universal Hasse Hypersurface Characterization of Non-Injective Verschiebung**:
over any perfect characteristic-$p$ field extension $K$ of $\mathbb{Z}/p\mathbb{Z}$, a matrix
$A \in M_r(K)$ factors the specialization map $(\mathbb{Z}/p\mathbb{Z})[X_{i,j}] \to+* K$ through
the reduced Hasse divisor ideal $(\mathcal{D}_r)$ if and only if `verschiebungAddHom p A` is not
injective, and if and only if `0 < verschiebungCorank A`. -/
theorem universal_hasse_divisor_noninjective_iff (p : ℕ) [Fact p.Prime] {r : ℕ}
    {K : Type*} [Field K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
    (A : Matrix (Fin r) (Fin r) K) :
    (evalMatrixAlgHom (k := ZMod p) A (universalHasseDet r (ZMod p)) = 0 ↔
        Ideal.span {universalHasseDet r (ZMod p)} ≤
          RingHom.ker (evalMatrixHom (k := ZMod p) A)) ∧
      (evalMatrixAlgHom (k := ZMod p) A (universalHasseDet r (ZMod p)) = 0 ↔
        ¬ Function.Injective (verschiebungAddHom p A)) ∧
      (evalMatrixAlgHom (k := ZMod p) A (universalHasseDet r (ZMod p)) = 0 ↔
        0 < verschiebungCorank A) := by
  rw [evalMatrixAlgHom_universalHasseDet]
  refine ⟨?_, ?_, (verschiebungCorank_pos_iff_det_eq_zero A).symm⟩
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, evalMatrixHom_universalHasseDet]
  · rw [injective_verschiebungAddHom_iff_det_ne_zero, not_not]

/-- **Legendre Reciprocal Involution Invariance of Verschiebung Operators**:
under $\lambda \mapsto \lambda^{-1}$ ($u \in K^\times$) over any finite field extension $K$ of
$\mathbb{Z}/p\mathbb{Z}$, Verschiebung operator bijectivity, Hasse--Witt nilpotence, and
Verschiebung corank are all strictly invariant. -/
theorem legendre_reciprocal_verschiebung_invariance (p : ℕ) [Fact p.Prime] {K : Type*}
    [Field K] [CharP K p] [Finite K] [Algebra (ZMod p) K] (u : Kˣ) :
    (Function.Bijective (verschiebungAddHom p (legendreHasseMatrix p u.inv)) ↔
        Function.Bijective (verschiebungAddHom p (legendreHasseMatrix p u.val))) ∧
      (IsHasseNilpotent p (legendreHasseMatrix p u.inv) ↔
        IsHasseNilpotent p (legendreHasseMatrix p u.val)) ∧
      verschiebungCorank (legendreHasseMatrix p u.inv) =
        verschiebungCorank (legendreHasseMatrix p u.val) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [bijective_verschiebung_legendre_iff, bijective_verschiebung_legendre_iff, ne_eq, ne_eq,
      aeval_inv_legendreHassePoly_eq_zero_iff]
  · rw [isHasseNilpotent_legendreHasseMatrix_iff, isHasseNilpotent_legendreHasseMatrix_iff,
      aeval_inv_legendreHassePoly_eq_zero_iff]
  · by_cases hz : Polynomial.aeval u.val (legendreHassePoly p) = 0
    · have hz_inv : Polynomial.aeval u.inv (legendreHassePoly p) = 0 :=
        (aeval_inv_legendreHassePoly_eq_zero_iff p u).mpr hz
      have hpos1 : 0 < verschiebungCorank (legendreHasseMatrix p u.inv) := by
        rw [verschiebungCorank_pos_iff_det_eq_zero, legendreHasseMatrix_det]
        exact hz_inv
      have hpos2 : 0 < verschiebungCorank (legendreHasseMatrix p u.val) := by
        rw [verschiebungCorank_pos_iff_det_eq_zero, legendreHasseMatrix_det]
        exact hz
      have hle1 := verschiebungCorank_le (legendreHasseMatrix p u.inv)
      have hle2 := verschiebungCorank_le (legendreHasseMatrix p u.val)
      omega
    · have hnz_inv : Polynomial.aeval u.inv (legendreHassePoly p) ≠ 0 := by
        rwa [ne_eq, aeval_inv_legendreHassePoly_eq_zero_iff]
      have hc1 : verschiebungCorank (legendreHasseMatrix p u.inv) = 0 := by
        rw [verschiebungCorank_eq_zero_iff_det_ne_zero, legendreHasseMatrix_det]
        exact hnz_inv
      have hc2 : verschiebungCorank (legendreHasseMatrix p u.val) = 0 := by
        rw [verschiebungCorank_eq_zero_iff_det_ne_zero, legendreHasseMatrix_det]
        exact hz
      rw [hc1, hc2]

/-- **Rank-$2$ Minor-Vanishing Characterization of Verschiebung Corank**:
over any field $K$ and $A \in M_2(K)$, positive corank $a(A) \ge 1$ holds iff all embedded
$2 \times 2$ minors vanish, and maximal corank $a(A) = 2$ holds iff all embedded $1 \times 1$
minors vanish. -/
theorem fin_two_minor_vanishing_iff_corank {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) :
    (1 ≤ verschiebungCorank A ↔
        ∀ f₁ f₂ : Fin 2 ↪ Fin 2, (A.submatrix f₁ f₂).det = 0) ∧
      (verschiebungCorank A = 2 ↔
        ∀ f₁ f₂ : Fin 1 ↪ Fin 2, (A.submatrix f₁ f₂).det = 0) := by
  refine ⟨?_, ?_⟩
  · rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, verschiebungCorank_pos_iff_det_eq_zero]
    constructor
    · intro hdet f₁ f₂
      let e₁ : Equiv.Perm (Fin 2) := Equiv.ofBijective f₁
        ((Fintype.bijective_iff_injective_and_card f₁).mpr ⟨f₁.injective, rfl⟩)
      let e₂ : Equiv.Perm (Fin 2) := Equiv.ofBijective f₂
        ((Fintype.bijective_iff_injective_and_card f₂).mpr ⟨f₂.injective, rfl⟩)
      have hsub : A.submatrix f₁ f₂ =
          (A.submatrix (e₂.symm.trans e₁) id).submatrix e₂ e₂ := by
        ext i j
        simp [e₁, e₂]
      rw [hsub, Matrix.det_submatrix_equiv_self e₂, Matrix.det_permute, hdet, mul_zero]
    · intro hall
      let idEmb : Fin 2 ↪ Fin 2 := Function.Embedding.refl (Fin 2)
      have hsub_id : A.submatrix idEmb idEmb = A := rfl
      rw [← hsub_id]
      exact hall idEmb idEmb
  · have hzero_iff : (∀ f₁ f₂ : Fin 1 ↪ Fin 2, (A.submatrix f₁ f₂).det = 0) ↔ A = 0 := by
      constructor
      · intro hall
        ext i j
        have hij := hall ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩
          ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩
        rw [Matrix.det_fin_one] at hij
        exact hij
      · rintro rfl f₁ f₂
        simp
    rw [hzero_iff]
    constructor
    · intro hcor
      have hle : A.rank ≤ 2 := Matrix.rank_le_width A
      have hr0 : A.rank = 0 := by
        rw [verschiebungCorank] at hcor
        omega
      rw [Matrix.rank, Module.finrank_zero_iff] at hr0
      ext i j
      have hmem : A.mulVecLin (Pi.single j 1) ∈ LinearMap.range A.mulVecLin :=
        ⟨Pi.single j 1, rfl⟩
      have hvec0 : A.mulVecLin (Pi.single j 1) = 0 :=
        congrArg Subtype.val (hr0.elim ⟨_, hmem⟩ 0)
      have hij := congrFun hvec0 i
      fin_cases j
      · simpa [Matrix.mulVec, dotProduct] using hij
      · simpa [Matrix.mulVec, dotProduct] using hij
    · rintro rfl
      exact verschiebungCorank_zero 2

/-- Unitary signature-$(r, s)$ corank and ordinary-locus synthesis over a characteristic-$p$ field:
for `finBlockDiag Aplus Aminus` over `[Field K] [CharP K p] [PerfectRing K p]`, vanishing of
`verschiebungCorank (finBlockDiag Aplus Aminus)` is simultaneously equivalent to bijectivity of
*both* partial Verschiebung operators `verschiebungAddHom p Aplus` and
`verschiebungAddHom p Aminus` and nonvanishing of `unitaryTotalHasseInv Aplus Aminus`. -/
theorem unitary_signature_corank_and_operator_synthesis (p : ℕ) [Fact p.Prime] {r s : ℕ}
    {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
    (Aplus : Matrix (Fin r) (Fin r) K) (Aminus : Matrix (Fin s) (Fin s) K) :
    (verschiebungCorank (finBlockDiag Aplus Aminus) = 0 ↔
        unitaryTotalHasseInv Aplus Aminus ≠ 0) ∧
      (verschiebungCorank (finBlockDiag Aplus Aminus) = 0 ↔
        Function.Bijective (verschiebungAddHom p Aplus) ∧
          Function.Bijective (verschiebungAddHom p Aminus)) ∧
      (verschiebungCorank (finBlockDiag Aplus Aminus) = 0 ↔
        verschiebungCorank Aplus = 0 ∧ verschiebungCorank Aminus = 0) := by
  have hcor : verschiebungCorank (finBlockDiag Aplus Aminus) = 0 ↔
      unitaryTotalHasseInv Aplus Aminus ≠ 0 := by
    rw [verschiebungCorank_eq_zero_iff_det_ne_zero, finBlockDiag_det_eq_unitaryTotalHasseInv]
  refine ⟨hcor, ?_, ?_⟩
  · rw [hcor, unitaryTotalHasseInv_eq_mul, mul_ne_zero_iff, plusHasseInv_def, minusHasseInv_def,
      bijective_verschiebungAddHom_iff_det_ne_zero_of_perfect,
      bijective_verschiebungAddHom_iff_det_ne_zero_of_perfect]
  · rw [hcor, unitaryTotalHasseInv_eq_mul, mul_ne_zero_iff, plusHasseInv_def, minusHasseInv_def,
      verschiebungCorank_eq_zero_iff_det_ne_zero, verschiebungCorank_eq_zero_iff_det_ne_zero]

/-- **Inert Unitary Weight-$(p^2 - 1)$ and Operator-Corank Synthesis**:
over any perfect characteristic-$p$ field $K$, the inert unitary Hasse invariant
$A_+ \mapsto h_{\mathrm{tot}}(A_+, (A_+^T)^{(p)})$ has Katz determinant weight $p^2 - 1$ on
$M_r(K)$, and its nonvanishing at $A_+$ is equivalent to bijectivity of `verschiebungAddHom p Aplus`
and to vanishing corank `verschiebungCorank Aplus = 0`. -/
theorem inert_unitary_weight_and_corank_synthesis (p : ℕ) [Fact p.Prime] {r : ℕ}
    {K : Type*} [Field K] [CharP K p] [PerfectRing K p] (Aplus : Matrix (Fin r) (Fin r) K) :
    IsVerschiebungWeightForm p (p ^ 2 - 1)
        (fun B : Matrix (Fin r) (Fin r) K ↦ unitaryTotalHasseInv B (frobMatrix p Bᵀ)) ∧
      (unitaryTotalHasseInv Aplus (frobMatrix p Aplusᵀ) ≠ 0 ↔
        Function.Bijective (verschiebungAddHom p Aplus)) ∧
      (unitaryTotalHasseInv Aplus (frobMatrix p Aplusᵀ) ≠ 0 ↔
        verschiebungCorank Aplus = 0) := by
  have hunit : unitaryTotalHasseInv Aplus (frobMatrix p Aplusᵀ) ≠ 0 ↔ Aplus.det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← isUnit_iff_ne_zero, ← iterFrobMatrix_one,
      isUnit_unitaryTotalHasse_conj_iff, plusHasseInv_def]
  refine ⟨isVerschiebungWeightForm_unitaryTotal_inert p r, ?_, ?_⟩
  · rw [hunit, bijective_verschiebungAddHom_iff_det_ne_zero_of_perfect]
  · rw [hunit, verschiebungCorank_eq_zero_iff_det_ne_zero]

local instance instFactPrimeThreeAtlas : Fact (Nat.Prime 3) := ⟨by decide⟩

local instance instCharPDualNumberAtlas {p : ℕ} {R : Type*} [CommRing R] [CharP R p] :
    CharP (DualNumber R) p where
  cast_eq_zero_iff n := by
    have hcast : (n : DualNumber R) = TrivSqZeroExt.inl (n : R) :=
      (TrivSqZeroExt.inl_natCast (R := R) (M := R) n).symm
    rw [hcast, TrivSqZeroExt.ext_iff, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero]
    simp [CharP.cast_eq_zero_iff R p n]

local instance instCharPFq9Atlas : CharP Fq9Carrier 3 := by
  refine ⟨fun n ↦ ?_⟩
  have hcast : (n : Fq9Carrier) = QuadraticAlgebra.C (n : ZMod 3) := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Nat.cast_succ, ih, Nat.cast_succ]
      ext
      · rfl
      · exact add_zero 0
  rw [hcast, QuadraticAlgebra.C_eq_zero_iff]
  exact CharP.cast_eq_zero_iff (ZMod 3) 3 n

/-- **Sharpness Counterexample Suite Across Verschiebung Hypotheses**:
simultaneously certifies that none of the foundational hypotheses can be omitted:
1. Katz weight $p - 1 \ne 0$: over $\mathbb{F}_9$ ($p = 3$), $\det$ is **not** a weight-$0$
   Verschiebung form,
2. Rank $r \ge 1$: at $r = 0$, `universalHasseDet 0 K` is **not** irreducible,
3. Domain coefficients: over $(\mathbb{Z}/2\mathbb{Z}) \times (\mathbb{Z}/2\mathbb{Z})$,
   `universalHasseDet 1` is **not** irreducible despite the base ring being reduced,
4. Reducedness for operator injectivity: over `DualNumber (ZMod p)`, `verschiebungAddHom p I_1` is
   **not** injective despite $\det(I_1) = 1 \in R^\times$,
5. Nilpotent kernel for Artinian lifting: along $\mathbb{Z}/6\mathbb{Z} \to
   \mathbb{Z}/3\mathbb{Z}$, `zmod6CounterexampleMatrix` is invertible mod $3$ yet **not**
   invertible mod $6$. -/
theorem verschiebung_rank_locus_sharpness_suite (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] :
    ¬ IsVerschiebungWeightForm 3 0 (fun A : Matrix (Fin 1) (Fin 1) Fq9Carrier ↦ A.det) ∧
      ¬ Irreducible (universalHasseDet 0 K) ∧
      (IsReduced (ZMod 2 × ZMod 2) ∧
        ¬ Irreducible (universalHasseDet 1 (ZMod 2 × ZMod 2))) ∧
      ¬ Function.Injective (verschiebungAddHom p
        (1 : Matrix (Fin 1) (Fin 1) (DualNumber (ZMod p)))) ∧
      (IsUnit (zmod6CounterexampleMatrix.map zmod6ToZMod3Hom).det ∧
        ¬ IsUnit zmod6CounterexampleMatrix.det) :=
  ⟨fq9_det_not_isVerschiebungWeightForm_zero.2,
    (not_irreducible_universalHasseDet_zero K).1,
    not_irreducible_universalHasseDet_prod_zmod2,
    (dualNumber_not_injective_verschiebung p 0).2.2.2.2.1,
    ⟨zmod6_lifting_sharpness_counterexample.2.2.2.1,
      zmod6_lifting_sharpness_counterexample.2.2.2.2.1⟩⟩

end UniversalOrdinaryAndSharpnessAtlas

end NumberTheory.UnitaryShimura.VerschiebungRankLocus
