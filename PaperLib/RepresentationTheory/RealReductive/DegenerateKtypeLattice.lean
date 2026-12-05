module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Archimedean Siegel Degenerate Principal Series and the Unitary $K$-Type Lattice

This module develops the algebraic and analytic representation theory of the archimedean Siegel
degenerate principal series $I_r(s, \chi_\ell)$ of $\mathrm{U}(r, r)$ restricted to its maximal
compact subgroup $K_\infty = \mathrm{U}(r) \times \mathrm{U}(r)$, following Kudla--Rallis and
Lee--Zhu: dominant highest-weight pairs, Weyl dimension ratios, unitary phase and Siegel Levi
characters, elementary $\mathfrak{p}_\pm$ root-step $L^1$ descent, the complete irreducibility
equivalence $2s + r + \ell \notin 2\mathbb{Z}$ ($r \ge 2$), complex Gamma intertwining recurrences,
real complementary series positivity and scalar uniqueness on $|s| < 1/2$, and wall sharpness.
-/

@[expose] public section

namespace RepresentationTheory.RealReductive.DegenerateKtypeLattice

open scoped BigOperators

/-! ### 1. Dominant Highest-Weight Lattice, Contragredient Pairs, and Weyl Dimension Ratios -/

/-- Ordered highest-weight pair for $\mathrm{U}(r) \times \mathrm{U}(r)$ with central twist. -/
@[scoped ext]
structure WeightPair (r : ℕ) where
  /-- Highest-weight integer tuple for the left compact unitary factor $\mathrm{U}(r)$. -/
  leftWt : Fin r → ℤ
  /-- Highest-weight integer tuple for the right compact unitary factor $\mathrm{U}(r)$. -/
  rightWt : Fin r → ℤ
  /-- Integer exponent of the central determinant character on the Siegel Levi subgroup. -/
  twistExp : ℤ

/-- Elementary root-lattice transition record specifying source, target, and active coordinate. -/
@[scoped ext]
structure RootStep (r : ℕ) where
  /-- Source highest-weight tuple on `Fin r` prior to the elementary root transition. -/
  srcWt : Fin r → ℤ
  /-- Target highest-weight tuple on `Fin r` produced by the elementary root transition. -/
  dstWt : Fin r → ℤ
  /-- Coordinate index in `Fin r` at which the unit weight shift occurs. -/
  coordIdx : Fin r

/-- Dominant highest-weight predicate on `Fin r → ℤ` requiring weakly decreasing coordinates. -/
def IsDominant {r : ℕ} (lam : Fin r → ℤ) : Prop := Antitone lam

/-- The zero weight tuple is dominant in every rank $r \in \mathbb{N}$. -/
theorem isDominant_zero (r : ℕ) : IsDominant (0 : Fin r → ℤ) := fun _ _ _ ↦ le_rfl

/-- Every constant integer tuple $(c, \dots, c)$ representing a determinant power is dominant. -/
theorem isDominant_const (r : ℕ) (c : ℤ) : IsDominant (fun _ : Fin r ↦ c) := fun _ _ _ ↦ le_rfl

/-- Contragredient highest-weight map sending $\lambda$ to $\lambda^\vee_i = -\lambda_{r-1-i}$. -/
def dualWt {r : ℕ} (lam : Fin r → ℤ) (i : Fin r) : ℤ := -lam i.rev

/-- Applying the contragredient map `dualWt` twice recovers the original integer tuple. -/
@[scoped simp]
theorem dualWt_involutive {r : ℕ} (lam : Fin r → ℤ) : dualWt (dualWt lam) = lam := by
  funext i
  simp [dualWt]

/-- A weight tuple is dominant if and only if its contragredient weight tuple is dominant. -/
theorem isDominant_dualWt_iff {r : ℕ} (lam : Fin r → ℤ) :
    IsDominant (dualWt lam) ↔ IsDominant lam := by
  have hfwd : ∀ {mu : Fin r → ℤ}, IsDominant mu → IsDominant (dualWt mu) := fun hmu i j hij ↦ by
    have hrev : _ ≤ _ := hmu (Fin.rev_anti hij)
    dsimp [dualWt]
    omega
  exact ⟨fun h ↦ by simpa [dualWt_involutive] using hfwd h, hfwd⟩

/-- Uniform determinant shift adding $m \in \mathbb{Z}$ to every coordinate of $\lambda$. -/
def shiftWt {r : ℕ} (m : ℤ) (lam : Fin r → ℤ) (i : Fin r) : ℤ := lam i + m

/-- Uniform determinant shifts preserve and reflect the dominant weight ordering. -/
theorem isDominant_shiftWt_iff {r : ℕ} (m : ℤ) (lam : Fin r → ℤ) :
    IsDominant (shiftWt m lam) ↔ IsDominant lam := by
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
  · have hstep : lam j + m ≤ lam i + m := h hij
    omega
  · have hstep : lam j ≤ lam i := h hij
    dsimp [shiftWt]
    omega

/-- Twisted contragredient partner weight $\nu_i = \ell - \lambda_{r-1-i}$ on the right factor. -/
def partnerWt {r : ℕ} (ell : ℤ) (lam : Fin r → ℤ) (i : Fin r) : ℤ := ell - lam i.rev

private lemma partnerWt_eq_shift {r : ℕ} (ell : ℤ) (lam : Fin r → ℤ) :
    partnerWt ell lam = shiftWt ell (dualWt lam) := by
  funext i
  dsimp [partnerWt, shiftWt, dualWt]
  ring

/-- Applying `partnerWt ell` twice is an involution on `Fin r → ℤ` for all $\ell \in \mathbb{Z}$. -/
@[scoped simp]
theorem partnerWt_involutive {r : ℕ} (ell : ℤ) (lam : Fin r → ℤ) :
    partnerWt ell (partnerWt ell lam) = lam := by
  funext i
  dsimp [partnerWt]
  rw [Fin.rev_rev]
  ring

/-- Twisted partner duality preserves and reflects the dominant weight condition. -/
theorem isDominant_partner_iff {r : ℕ} (ell : ℤ) (lam : Fin r → ℤ) :
    IsDominant (partnerWt ell lam) ↔ IsDominant lam := by
  rw [partnerWt_eq_shift, isDominant_shiftWt_iff, isDominant_dualWt_iff]

/-- Predicate on `WeightPair r` requiring dominant left weight and twisted partner right weight. -/
def IsSiegelPair {r : ℕ} (p : WeightPair r) : Prop :=
  IsDominant p.leftWt ∧ IsDominant p.rightWt ∧ p.rightWt = partnerWt p.twistExp p.leftWt

/-- Constructor packaging $\lambda$ and twist $\ell$ into its Siegel $K_\infty$-type pair. -/
def mkSiegelPair {r : ℕ} (ell : ℤ) (lam : Fin r → ℤ) : WeightPair r := ⟨lam, partnerWt ell lam, ell⟩

/-- For every dominant weight $\lambda$, `mkSiegelPair ell lam` satisfies `IsSiegelPair`. -/
theorem isSiegelPair_mk {r : ℕ} (ell : ℤ) {lam : Fin r → ℤ} (hlam : IsDominant lam) :
    IsSiegelPair (mkSiegelPair ell lam) :=
  ⟨hlam, (isDominant_partner_iff ell lam).mpr hlam, rfl⟩

/-- Coordinate weight sum $\sum_{i=0}^{r-1} \lambda_i$ measuring central $\mathrm{U}(1)$ degree. -/
def wtSum {r : ℕ} (lam : Fin r → ℤ) : ℤ := ∑ i : Fin r, lam i

/-- Contragredient duality negates the total coordinate weight sum. -/
@[scoped simp]
theorem wtSum_dualWt {r : ℕ} (lam : Fin r → ℤ) : wtSum (dualWt lam) = -wtSum lam := by
  dsimp [wtSum, dualWt]
  rw [Finset.sum_neg_distrib]
  congr 1
  exact Equiv.sum_comp Fin.revPerm lam

/-- The coordinate sum of the $\ell$-twisted partner weight equals $r \ell - \sum_i \lambda_i$. -/
theorem wtSum_partnerWt {r : ℕ} (ell : ℤ) (lam : Fin r → ℤ) :
    wtSum (partnerWt ell lam) = (r : ℤ) * ell - wtSum lam := by
  have hshift : wtSum (shiftWt ell (dualWt lam)) = wtSum (dualWt lam) + (r : ℤ) * ell := by
    dsimp [wtSum, shiftWt]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [partnerWt_eq_shift, hshift, wtSum_dualWt]
  ring

/-- Total central character degree $\sum_i \mu_i + \sum_i \nu_i$ of a compact weight pair. -/
def pairCentralSum {r : ℕ} (p : WeightPair r) : ℤ := wtSum p.leftWt + wtSum p.rightWt

/-- Every Siegel $K_\infty$-type pair $(\mu, \nu)$ satisfies $\sum_i \mu_i + \sum_i \nu_i = r \ell$
and congruence modulo $r$. -/
theorem siegelPair_central_sum {r : ℕ} {p : WeightPair r} (hp : IsSiegelPair p) :
    pairCentralSum p = (r : ℤ) * p.twistExp ∧ (r : ℤ) ∣ pairCentralSum p := by
  rcases hp with ⟨_, _, hright⟩
  have hsum : pairCentralSum p = (r : ℤ) * p.twistExp := by
    dsimp [pairCentralSum]
    rw [hright, wtSum_partnerWt]
    ring
  exact ⟨hsum, ⟨p.twistExp, hsum⟩⟩

/-- Regularity predicate on torus tuples $z : \mathrm{Fin}\,r \to K$ requiring injective entries. -/
def IsRegularTorus {K : Type*} {r : ℕ} (z : Fin r → K) : Prop := Function.Injective z

/-- Explicit genus-two regular torus witness $(1, -1)$ over any characteristic-zero field. -/
theorem isRegularTorus_fin_two (K : Type*) [Field K] [CharZero K] :
    IsRegularTorus (![(1 : K), (-1 : K)] : Fin 2 → K) := by
  intro i j hij
  fin_cases i
  · fin_cases j
    · rfl
    · have hval : (1 : K) = -1 := hij
      exact absurd (by linear_combination hval : (2 : K) = 0) two_ne_zero
  · fin_cases j
    · have hval : (-1 : K) = 1 := hij
      exact absurd (by linear_combination -hval : (2 : K) = 0) two_ne_zero
    · rfl

/-- Vandermonde Weyl torus denominator $\Delta_r(z) = \prod_{i < j} (z_i - z_j)$ over a ring. -/
def weylTorusDen {K : Type*} [CommRing K] {r : ℕ} (z : Fin r → K) : K :=
  ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (z i - z j)

/-- Over any field, the Weyl torus denominator $\Delta_r(z)$ is nonzero iff $z$ is regular. -/
theorem weylTorusDen_ne_zero {K : Type*} [Field K] {r : ℕ} (z : Fin r → K) :
    weylTorusDen z ≠ 0 ↔ IsRegularTorus z := by
  unfold weylTorusDen IsRegularTorus
  simp_rw [Finset.prod_ne_zero_iff, Finset.mem_Ioi, sub_ne_zero]
  refine ⟨fun h i j hij ↦ ?_, fun h i _ j hij heq ↦ hij.ne (h heq)⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (h i (Finset.mem_univ i) j hlt)
  · rfl
  · exact absurd hij.symm (h j (Finset.mem_univ j) i hgt)

/-- Weyl dimension numerator $\prod_{i < j} (\lambda_i - \lambda_j + j - i)$ in a ring $K$. -/
def weylDimNum (K : Type*) [CommRing K] {r : ℕ} (lam : Fin r → ℤ) : K :=
  ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, ((lam i : K) - (lam j : K) + ((j.1 : K) - (i.1 : K)))

/-- Weyl dimension denominator $\prod_{i < j} (j - i)$ evaluated in a ring $K$. -/
def weylDimDen (K : Type*) [CommRing K] {r : ℕ} : K :=
  ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, ((j.1 : K) - (i.1 : K))

/-- Weyl dimension ratio $\dim \mathrm{F}_\lambda$ over a field $K$. -/
def weylDimRatio (K : Type*) [Field K] {r : ℕ} (lam : Fin r → ℤ) : K :=
  weylDimNum K lam / weylDimDen K (r := r)

/-- Joint dimension ratio $\dim(\mathrm{F}_\mu \boxtimes \mathrm{F}_\nu)$ of a $K_\infty$-pair. -/
def ktypeDimRatio (K : Type*) [Field K] {r : ℕ} (p : WeightPair r) : K :=
  weylDimRatio K p.leftWt * weylDimRatio K p.rightWt

/-- Over any characteristic-zero field $K$, the Weyl dimension denominator is strictly nonzero. -/
theorem weylDimDen_ne_zero (K : Type*) [Field K] [CharZero K] (r : ℕ) :
    weylDimDen K (r := r) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ hj ↦
    sub_ne_zero.mpr fun heq ↦ (Finset.mem_Ioi.mp hj).ne' (Fin.ext (Nat.cast_injective heq))

/-- Over a characteristic-zero field, the trivial weight $\lambda = 0$ has Weyl dimension $1$. -/
@[scoped simp]
theorem weylDimRatio_zero (K : Type*) [Field K] [CharZero K] (r : ℕ) :
    weylDimRatio K (0 : Fin r → ℤ) = 1 := by
  unfold weylDimRatio
  rw [show weylDimNum K (0 : Fin r → ℤ) = weylDimDen K (r := r) by simp [weylDimNum, weylDimDen]]
  exact div_self (weylDimDen_ne_zero K r)

/-- For every dominant weight $\lambda$, the real Weyl dimension ratio is strictly positive. -/
theorem weylDimRatio_real_pos {r : ℕ} {lam : Fin r → ℤ} (hlam : IsDominant lam) :
    0 < weylDimRatio ℝ lam := by
  refine div_pos (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_)
    (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_)
  · have hij : i < j := Finset.mem_Ioi.mp hj
    have hle : (lam j : ℝ) ≤ (lam i : ℝ) := Int.cast_le.mpr (hlam hij.le)
    have hlt : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
    linarith
  · have hij : i < j := Finset.mem_Ioi.mp hj
    have hlt : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
    linarith

/-- Over any characteristic-zero field, every dominant weight has nonzero Weyl dimension ratio. -/
theorem weylDimRatio_ne_zero (K : Type*) [Field K] [CharZero K] {r : ℕ}
    {lam : Fin r → ℤ} (hlam : IsDominant lam) : weylDimRatio K lam ≠ 0 := by
  refine div_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_) (weylDimDen_ne_zero K r)
  have hij_fin : i < j := Finset.mem_Ioi.mp hj
  have hle : lam j ≤ lam i := hlam hij_fin.le
  have hij : (i.1 : ℤ) < (j.1 : ℤ) := Nat.cast_lt.mpr hij_fin
  have hpos : (0 : ℤ) < (lam i - lam j) + ((j.1 : ℤ) - (i.1 : ℤ)) := by omega
  have hcast : (((lam i - lam j) + ((j.1 : ℤ) - (i.1 : ℤ)) : ℤ) : K) =
      (lam i : K) - (lam j : K) + ((j.1 : K) - (i.1 : K)) := by
    push_cast
    ring
  rw [← hcast]
  exact Int.cast_ne_zero.mpr hpos.ne'

/-- Uniform determinant shifts leave the Weyl dimension ratio invariant. -/
theorem weylDimRatio_shiftWt (K : Type*) [Field K] {r : ℕ} (m : ℤ) (lam : Fin r → ℤ) :
    weylDimRatio K (shiftWt m lam) = weylDimRatio K lam := by
  unfold weylDimRatio weylDimNum shiftWt
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  push_cast
  ring

private lemma prod_ioi_rev_swap {M : Type*} [CommMonoid M] {r : ℕ} (f : Fin r → Fin r → M) :
    (∏ i : Fin r, ∏ j ∈ Finset.Ioi i, f j.rev i.rev) =
      ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, f i j := by
  rw [Finset.prod_sigma' Finset.univ (fun i : Fin r ↦ Finset.Ioi i) (fun i j ↦ f j.rev i.rev)]
  rw [Finset.prod_sigma' Finset.univ (fun i : Fin r ↦ Finset.Ioi i) (fun i j ↦ f i j)]
  refine Finset.prod_nbij' (fun x ↦ ⟨x.2.rev, x.1.rev⟩) (fun x ↦ ⟨x.2.rev, x.1.rev⟩)
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx
    rw [Finset.mem_sigma, Finset.mem_Ioi] at hx ⊢
    exact ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr hx.2⟩
  · intro x hx
    rw [Finset.mem_sigma, Finset.mem_Ioi] at hx ⊢
    exact ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr hx.2⟩
  · rintro ⟨a, b⟩ _
    simp [Fin.rev_rev]
  · rintro ⟨a, b⟩ _
    simp [Fin.rev_rev]

/-- Contragredient duality preserves the Weyl dimension ratio over any field. -/
theorem weylDimRatio_dualWt (K : Type*) [Field K] {r : ℕ} (lam : Fin r → ℤ) :
    weylDimRatio K (dualWt lam) = weylDimRatio K lam := by
  unfold weylDimRatio weylDimNum dualWt
  congr 1
  have hcast_lhs :
      (∏ i : Fin r, ∏ j ∈ Finset.Ioi i,
          (((-lam i.rev : ℤ) : K) - ((-lam j.rev : ℤ) : K) + ((j.1 : K) - (i.1 : K)))) =
        ∏ i : Fin r, ∏ j ∈ Finset.Ioi i,
          ((lam j.rev : K) - (lam i.rev : K) + ((i.rev.1 : K) - (j.rev.1 : K))) := by
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ioi] at hj
    have hi : i.rev.1 + i.1 + 1 = r := by
      rw [Fin.val_rev]
      omega
    have hjv : j.rev.1 + j.1 + 1 = r := by
      rw [Fin.val_rev]
      omega
    have hrev_diff : (j.1 : ℤ) - (i.1 : ℤ) = (i.rev.1 : ℤ) - (j.rev.1 : ℤ) := by omega
    have h1 : (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : K) = (((i.rev.1 : ℤ) - (j.rev.1 : ℤ) : ℤ) : K) :=
      congrArg Int.cast hrev_diff
    push_cast at h1 ⊢
    linear_combination h1
  rw [hcast_lhs]
  exact prod_ioi_rev_swap (fun a b ↦ (lam a : K) - (lam b : K) + ((b.1 : K) - (a.1 : K)))

/-- Every Siegel $K_\infty$-type pair $(\mu, \nu)$ has joint dimension equal to $(\dim \mu)^2$. -/
theorem ktypeDimRatio_eq_sq (K : Type*) [Field K] {r : ℕ} {p : WeightPair r}
    (hp : IsSiegelPair p) :
    ktypeDimRatio K p = weylDimRatio K p.leftWt ^ 2 := by
  rcases hp with ⟨_, _, hright⟩
  unfold ktypeDimRatio
  rw [hright, partnerWt_eq_shift, weylDimRatio_shiftWt, weylDimRatio_dualWt, sq]

/-! ### 2. Unitary Phase Character and Siegel Parabolic Levi Character -/

/-- Normalized archimedean complex modulus $|z|_{\mathbb{C}} = \|z\|^2 \in \mathbb{R}$. -/
noncomputable def complexMod (z : ℂ) : ℝ := ‖z‖ ^ 2

/-- Positivity and multiplicativity of the complex local-field modulus $|z|_{\mathbb{C}}$. -/
theorem complexMod_pos_and_mul {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    0 < complexMod z ∧ complexMod (z * w) = complexMod z * complexMod w :=
  ⟨sq_pos_of_pos (norm_pos_iff.mpr hz), by unfold complexMod
                                           rw [norm_mul, mul_pow]⟩

/-- Unitary angular phase character $\chi_\ell(z) = (z / \|z\|)^\ell$ on $\mathbb{C}^\times$. -/
noncomputable def phaseChar (ell : ℤ) (z : ℂ) : ℂ := (z / (‖z‖ : ℂ)) ^ ell

/-- For every nonzero complex number $z \ne 0$, `phaseChar ell z` is nonzero and has norm $1$. -/
theorem norm_phaseChar {z : ℂ} (hz : z ≠ 0) (ell : ℤ) :
    phaseChar ell z ≠ 0 ∧ ‖phaseChar ell z‖ = 1 := by
  unfold phaseChar
  refine ⟨zpow_ne_zero ell (div_ne_zero hz (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))),
    ?_⟩
  rw [norm_zpow, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
    div_self (norm_ne_zero_iff.mpr hz), one_zpow]

/-- Multiplicativity of `phaseChar ell` on nonzero complex numbers $z, w \ne 0$. -/
theorem phaseChar_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (ell : ℤ) :
    phaseChar ell (z * w) = phaseChar ell z * phaseChar ell w := by
  unfold phaseChar
  have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
  rw [show (z * w) / (‖z * w‖ : ℂ) = (z / (‖z‖ : ℂ)) * (w / (‖w‖ : ℂ)) by
    rw [norm_mul, Complex.ofReal_mul]
    field_simp, mul_zpow]

/-- Negating the exponent $\ell$ conjugates the unitary phase character when $z \ne 0$. -/
theorem phaseChar_neg_conj {z : ℂ} (hz : z ≠ 0) (ell : ℤ) :
    phaseChar (-ell) z = starRingEnd ℂ (phaseChar ell z) := by
  unfold phaseChar
  set u : ℂ := z / (‖z‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    exact div_self (norm_ne_zero_iff.mpr hz)
  have hu_mul : starRingEnd ℂ u * u = 1 := by
    rw [Complex.conj_mul', hu_norm, Complex.ofReal_one, one_pow]
  rw [zpow_neg, ← inv_zpow, (eq_inv_of_mul_eq_one_left hu_mul).symm, map_zpow₀]

/-- Siegel parabolic Levi character $\chi_{s,\ell}(A)$ on $r \times r$ complex matrices. -/
noncomputable def siegelChar {r : ℕ} (s : ℂ) (ell : ℤ) (A : Matrix (Fin r) (Fin r) ℂ) : ℂ :=
  ((complexMod A.det : ℝ) : ℂ) ^ s * phaseChar ell A.det

/-- For every invertible complex matrix ($\det A \ne 0$), `siegelChar s ell A` is nonzero and has
norm $|\det A|_{\mathbb{C}}^{\mathrm{Re}(s)}$. -/
theorem norm_siegelChar {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hdet : A.det ≠ 0)
    (s : ℂ) (ell : ℤ) :
    siegelChar s ell A ≠ 0 ∧ ‖siegelChar s ell A‖ = (complexMod A.det) ^ s.re := by
  unfold siegelChar
  have hmod : 0 < complexMod A.det := (complexMod_pos_and_mul hdet 1).1
  have hcpow : ((complexMod A.det : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hmod.ne')]
    exact Complex.exp_ne_zero _
  have hphase := norm_phaseChar hdet ell
  refine ⟨mul_ne_zero hcpow hphase.1, ?_⟩
  rw [norm_mul, hphase.2, mul_one]
  exact Complex.norm_cpow_eq_rpow_re_of_pos hmod s

/-- Multiplicativity of `siegelChar s ell` on invertible $r \times r$ complex matrix pairs. -/
theorem siegelChar_mul {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) (s : ℂ) (ell : ℤ) :
    siegelChar s ell (A * B) = siegelChar s ell A * siegelChar s ell B := by
  unfold siegelChar
  rw [Matrix.det_mul, (complexMod_pos_and_mul hA B.det).2, phaseChar_mul hA hB ell]
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (complexMod_pos_and_mul hA 1).1.le
    (complexMod_pos_and_mul hB 1).1.le]
  ring

/-- On matrices with $\|\det A\| = 1$, `siegelChar s ell A` equals $(\det A)^\ell$. -/
theorem siegelChar_unitary_det {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ}
    (hu : ‖A.det‖ = 1) (s : ℂ) (ell : ℤ) : siegelChar s ell A = A.det ^ ell := by
  unfold siegelChar complexMod phaseChar
  rw [hu, one_pow, Complex.ofReal_one, Complex.one_cpow, one_mul, div_one]

/-- On the imaginary axis $\mathrm{Re}(s) = 0$, `siegelChar` has unit norm when $\det A \ne 0$. -/
theorem norm_siegelChar_imag {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hdet : A.det ≠ 0)
    {s : ℂ} (hs : s.re = 0) (ell : ℤ) : ‖siegelChar s ell A‖ = 1 := by
  rw [(norm_siegelChar hdet s ell).2, hs, Real.rpow_zero]

/-! ### 3. Elementary $\mathfrak{p}_\pm$ Root-Step Operators and $L^1$-Norm Connectedness -/

/-- Elementary $\mathfrak{p}_+$ raising operator adding $1$ to coordinate $j$ of $\lambda$. -/
def raiseWt {r : ℕ} (j : Fin r) (lam : Fin r → ℤ) (i : Fin r) : ℤ :=
  if i = j then lam i + 1 else lam i

/-- Elementary $\mathfrak{p}_-$ lowering operator subtracting $1$ at coordinate $j$ of $\lambda$. -/
def lowerWt {r : ℕ} (j : Fin r) (lam : Fin r → ℤ) (i : Fin r) : ℤ :=
  if i = j then lam i - 1 else lam i

private lemma raiseWt_self_eq {r : ℕ} (j : Fin r) (lam : Fin r → ℤ) :
    raiseWt j lam j = lam j + 1 := by simp [raiseWt]

private lemma raiseWt_ne_eq {r : ℕ} {i j : Fin r} (hij : i ≠ j) (lam : Fin r → ℤ) :
    raiseWt j lam i = lam i := by simp [raiseWt, hij]

private lemma lowerWt_self_eq {r : ℕ} (j : Fin r) (lam : Fin r → ℤ) :
    lowerWt j lam j = lam j - 1 := by simp [lowerWt]

private lemma lowerWt_ne_eq {r : ℕ} {i j : Fin r} (hij : i ≠ j) (lam : Fin r → ℤ) :
    lowerWt j lam i = lam i := by simp [lowerWt, hij]

/-- Lowering at index $j$ immediately after raising at index $j$ restores $\lambda$. -/
@[scoped simp]
theorem lowerWt_raiseWt {r : ℕ} (j : Fin r) (lam : Fin r → ℤ) :
    lowerWt j (raiseWt j lam) = lam := by
  funext i
  dsimp [lowerWt, raiseWt]
  split_ifs
  · omega
  · rfl

/-- Raising at index $j$ immediately after lowering at index $j$ restores $\lambda$. -/
@[scoped simp]
theorem raiseWt_lowerWt {r : ℕ} (j : Fin r) (lam : Fin r → ℤ) :
    raiseWt j (lowerWt j lam) = lam := by
  funext i
  dsimp [raiseWt, lowerWt]
  split_ifs
  · omega
  · rfl

/-- Contragredient duality intertwines raising at $j$ with lowering at `j.rev`. -/
theorem dualWt_raiseWt {r : ℕ} (j : Fin r) (lam : Fin r → ℤ) :
    dualWt (raiseWt j lam) = lowerWt j.rev (dualWt lam) := by
  funext i
  dsimp [dualWt, raiseWt, lowerWt]
  by_cases h : i.rev = j
  · have hi : i = j.rev := by rw [← h, Fin.rev_rev]
    subst hi
    simp only [Fin.rev_rev, ↓reduceIte]
    omega
  · have hi : i ≠ j.rev := fun heq ↦ h (by rw [heq, Fin.rev_rev])
    simp only [h, hi, ↓reduceIte]

/-- Admissibility condition for raising $\lambda$ at index $j$ inside the dominant cone, with an
explicit $1 \le j$ guard on predecessor indexing. -/
def CanRaise {r : ℕ} (j : Fin r) (lam : Fin r → ℤ) : Prop :=
  ∀ h : 1 ≤ j.1, lam j < lam ⟨j.1 - 1, by omega⟩

/-- Admissibility condition for lowering $\lambda$ at index $j$ inside the dominant cone. -/
def CanLower {r : ℕ} (j : Fin r) (lam : Fin r → ℤ) : Prop :=
  ∀ h : j.1 + 1 < r, lam ⟨j.1 + 1, h⟩ < lam j

/-- Predicate certifying that a `RootStep` record represents an admissible dominant raising step. -/
def IsRaiseStep {r : ℕ} (st : RootStep r) : Prop :=
  IsDominant st.srcWt ∧ CanRaise st.coordIdx st.srcWt ∧ st.dstWt = raiseWt st.coordIdx st.srcWt

/-- Predicate certifying that a `RootStep` record is an admissible dominant lowering step. -/
def IsLowerStep {r : ℕ} (st : RootStep r) : Prop :=
  IsDominant st.srcWt ∧ CanLower st.coordIdx st.srcWt ∧ st.dstWt = lowerWt st.coordIdx st.srcWt

/-- Raising at $j = 0$ and lowering at $j = r - 1$ are admissible on all of $\mathbb{Z}^r$. -/
theorem boundary_steps_ok {r : ℕ} (lam : Fin r → ℤ) :
    (∀ j : Fin r, j.1 = 0 → CanRaise j lam) ∧
      (∀ j : Fin r, j.1 + 1 = r → CanLower j lam) :=
  ⟨fun _ hj hge ↦ by omega, fun _ hj hlt ↦ by omega⟩

/-- For a dominant weight $\lambda$, `raiseWt j lam` remains dominant iff `CanRaise j lam` holds. -/
theorem isDominant_raise_iff {r : ℕ} {lam : Fin r → ℤ} (hlam : IsDominant lam) (j : Fin r) :
    IsDominant (raiseWt j lam) ↔ CanRaise j lam := by
  refine ⟨fun hdom hge ↦ ?_, fun hcan a b hab ↦ ?_⟩
  · have hle : (⟨j.1 - 1, by omega⟩ : Fin r) ≤ j := Nat.sub_le j.1 1
    have hne : (⟨j.1 - 1, by omega⟩ : Fin r) ≠ j := fun heq ↦ by
      have hv : j.1 - 1 = j.1 := congrArg Fin.val heq
      omega
    have hstep : raiseWt j lam j ≤ raiseWt j lam ⟨j.1 - 1, by omega⟩ := hdom hle
    rw [raiseWt_self_eq, raiseWt_ne_eq hne] at hstep
    omega
  · dsimp [raiseWt]
    by_cases hb : b = j
    · subst hb
      by_cases ha : a = b
      · subst ha
        omega
      · have hlt : a.1 < b.1 := lt_of_le_of_ne hab (Fin.val_ne_of_ne ha)
        have h1 : lam b < lam ⟨b.1 - 1, by omega⟩ := hcan (by omega)
        have h2 : lam ⟨b.1 - 1, by omega⟩ ≤ lam a := hlam (Nat.le_sub_one_of_lt hlt)
        simp only [↓reduceIte, ha]
        omega
    · simp only [hb, ↓reduceIte]
      by_cases ha : a = j
      · subst ha
        simp only [↓reduceIte]
        have h1 : lam b ≤ lam a := hlam hab
        omega
      · simp only [ha, ↓reduceIte]
        exact hlam hab

/-- For a dominant weight $\lambda$, `lowerWt j lam` remains dominant iff `CanLower j lam` holds. -/
theorem isDominant_lower_iff {r : ℕ} {lam : Fin r → ℤ} (hlam : IsDominant lam) (j : Fin r) :
    IsDominant (lowerWt j lam) ↔ CanLower j lam := by
  have hdual_eq : dualWt (lowerWt j lam) = raiseWt j.rev (dualWt lam) := by
    have h := congrArg dualWt (dualWt_raiseWt j.rev (dualWt lam))
    rwa [dualWt_involutive, dualWt_involutive, Fin.rev_rev, eq_comm] at h
  rw [← isDominant_dualWt_iff (lowerWt j lam), hdual_eq,
    isDominant_raise_iff ((isDominant_dualWt_iff lam).mpr hlam) j.rev]
  unfold CanRaise CanLower dualWt
  have hidx : ∀ (hlt : j.1 + 1 < r) (hge : 1 ≤ j.rev.1),
      (⟨j.rev.1 - 1, by omega⟩ : Fin r).rev = ⟨j.1 + 1, hlt⟩ := fun _ _ ↦ by
    ext
    rw [Fin.val_rev]
    dsimp
    omega
  refine ⟨fun h hlt ↦ ?_, fun h hge ↦ ?_⟩
  · have hge : 1 ≤ j.rev.1 := by
      rw [Fin.val_rev]
      omega
    have hstep := h hge
    rw [Fin.rev_rev, hidx hlt hge] at hstep
    omega
  · have hlt : j.1 + 1 < r := by
      rw [Fin.val_rev] at hge
      omega
    have hstep := h hlt
    rw [Fin.rev_rev, hidx hlt hge]
    omega

private lemma canLower_raiseWt_aux {r : ℕ} {lam : Fin r → ℤ} (hlam : IsDominant lam) (j : Fin r) :
    CanLower j (raiseWt j lam) := fun hlt ↦ by
  have hne : (⟨j.1 + 1, hlt⟩ : Fin r) ≠ j := fun heq ↦ by
    have hv : j.1 + 1 = j.1 := congrArg Fin.val heq
    omega
  rw [raiseWt_self_eq, raiseWt_ne_eq hne]
  have h1 : lam ⟨j.1 + 1, hlt⟩ ≤ lam j := hlam (Nat.le_succ j.1)
  omega

private lemma canRaise_lowerWt_aux {r : ℕ} {lam : Fin r → ℤ} (hlam : IsDominant lam) (j : Fin r) :
    CanRaise j (lowerWt j lam) := fun hge ↦ by
  have hne : (⟨j.1 - 1, by omega⟩ : Fin r) ≠ j := fun heq ↦ by
    have hv : j.1 - 1 = j.1 := congrArg Fin.val heq
    omega
  rw [lowerWt_self_eq, lowerWt_ne_eq hne]
  have h1 : lam j ≤ lam ⟨j.1 - 1, by omega⟩ := hlam (Nat.sub_le j.1 1)
  omega

/-- Total $L^1$ lattice norm $\|\lambda\|_1 = \sum_{i=0}^{r-1} |\lambda_i| \in \mathbb{N}$. -/
def wtNorm {r : ℕ} (lam : Fin r → ℤ) : ℕ := ∑ i : Fin r, (lam i).natAbs

/-- The $L^1$ weight norm vanishes if and only if $\lambda = 0$. -/
theorem wtNorm_eq_zero_iff {r : ℕ} (lam : Fin r → ℤ) : wtNorm lam = 0 ↔ lam = 0 := by
  unfold wtNorm
  rw [Finset.sum_eq_zero_iff]
  refine ⟨fun h ↦ funext fun i ↦ Int.natAbs_eq_zero.mp (h i (Finset.mem_univ i)), fun h i _ ↦ ?_⟩
  rw [h]
  rfl

private lemma wtNorm_lower_of_pos {r : ℕ} {lam : Fin r → ℤ} {j : Fin r} (hpos : 0 < lam j) :
    wtNorm (lowerWt j lam) + 1 = wtNorm lam := by
  unfold wtNorm
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (lowerWt j lam i).natAbs) (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ (fun i ↦ (lam i).natAbs) (Finset.mem_univ j),
    show (∑ i ∈ Finset.univ.erase j, (lowerWt j lam i).natAbs) =
      ∑ i ∈ Finset.univ.erase j, (lam i).natAbs from
      Finset.sum_congr rfl fun i hi ↦ by rw [lowerWt_ne_eq (Finset.ne_of_mem_erase hi)],
    lowerWt_self_eq]
  omega

private lemma wtNorm_raise_of_neg {r : ℕ} {lam : Fin r → ℤ} {j : Fin r} (hneg : lam j < 0) :
    wtNorm (raiseWt j lam) + 1 = wtNorm lam := by
  unfold wtNorm
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (raiseWt j lam i).natAbs) (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ (fun i ↦ (lam i).natAbs) (Finset.mem_univ j),
    show (∑ i ∈ Finset.univ.erase j, (raiseWt j lam i).natAbs) =
      ∑ i ∈ Finset.univ.erase j, (lam i).natAbs from
      Finset.sum_congr rfl fun i hi ↦ by rw [raiseWt_ne_eq (Finset.ne_of_mem_erase hi)],
    raiseWt_self_eq]
  omega

/-- Every nonzero tuple admits an admissible lowering or raising step strictly decreasing its
$L^1$ norm by $1$. -/
theorem exists_descent_step {r : ℕ} {lam : Fin r → ℤ} (hne : lam ≠ 0) :
    ∃ j : Fin r,
      (0 < lam j ∧ CanLower j lam ∧ wtNorm (lowerWt j lam) + 1 = wtNorm lam) ∨
        (lam j < 0 ∧ CanRaise j lam ∧ wtNorm (raiseWt j lam) + 1 = wtNorm lam) := by
  classical
  by_cases hpos : ∃ i : Fin r, 0 < lam i
  · let posSet : Finset (Fin r) := Finset.univ.filter (fun i : Fin r ↦ 0 < lam i)
    have hne_set : posSet.Nonempty :=
      let ⟨i, hi⟩ := hpos
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let j : Fin r := posSet.max' hne_set
    have hj_pos : 0 < lam j := (Finset.mem_filter.mp (Finset.max'_mem posSet hne_set)).2
    refine ⟨j, Or.inl ⟨hj_pos, fun hlt ↦ ?_, wtNorm_lower_of_pos hj_pos⟩⟩
    by_contra hnot
    have hmem : (⟨j.1 + 1, hlt⟩ : Fin r) ∈ posSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hj_pos (not_lt.mp hnot)⟩
    have hval : j.1 + 1 ≤ j.1 := Finset.le_max' posSet _ hmem
    omega
  · have hneg_ex : ∃ i : Fin r, lam i < 0 := by
      by_contra hall
      refine hne (funext fun i ↦ ?_)
      have h1 : ¬ 0 < lam i := fun hi ↦ hpos ⟨i, hi⟩
      have h2 : ¬ lam i < 0 := fun hi ↦ hall ⟨i, hi⟩
      change lam i = 0
      omega
    let negSet : Finset (Fin r) := Finset.univ.filter (fun i : Fin r ↦ lam i < 0)
    have hne_set : negSet.Nonempty :=
      let ⟨i, hi⟩ := hneg_ex
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let j : Fin r := negSet.min' hne_set
    have hj_neg : lam j < 0 := (Finset.mem_filter.mp (Finset.min'_mem negSet hne_set)).2
    refine ⟨j, Or.inr ⟨hj_neg, fun hge ↦ ?_, wtNorm_raise_of_neg hj_neg⟩⟩
    by_contra hnot
    have hmem : (⟨j.1 - 1, by omega⟩ : Fin r) ∈ negSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (not_lt.mp hnot) hj_neg⟩
    have hval : j.1 ≤ j.1 - 1 := Finset.min'_le negSet _ hmem
    omega

/-- Closure predicate for subsets of `Fin r → ℤ` invariant under all admissible dominant steps. -/
def IsStepClosed {r : ℕ} (S : Set (Fin r → ℤ)) : Prop :=
  (∀ lam ∈ S, IsDominant lam → ∀ j : Fin r, CanRaise j lam → raiseWt j lam ∈ S) ∧
    (∀ lam ∈ S, IsDominant lam → ∀ j : Fin r, CanLower j lam → lowerWt j lam ∈ S)

/-- The full dominant cone $\Lambda_r^+$ is closed under admissible raising and lowering steps. -/
theorem isStepClosed_dominant (r : ℕ) : IsStepClosed {lam : Fin r → ℤ | IsDominant lam} :=
  ⟨fun _ _ hdom j hcan ↦ (isDominant_raise_iff hdom j).mpr hcan,
    fun _ _ hdom j hcan ↦ (isDominant_lower_iff hdom j).mpr hcan⟩

private lemma stepClosed_mem_of_norm {r : ℕ} {S : Set (Fin r → ℤ)}
    (hclosed : IsStepClosed S) (hzero : (0 : Fin r → ℤ) ∈ S) :
    ∀ n : ℕ, ∀ lam : Fin r → ℤ, wtNorm lam = n → IsDominant lam → lam ∈ S
  | 0, lam, hn, _ => by rwa [(wtNorm_eq_zero_iff lam).mp hn]
  | n + 1, lam, hn, hlam => by
      have hne : lam ≠ 0 := fun hz ↦ by
        rw [(wtNorm_eq_zero_iff lam).mpr hz] at hn
        omega
      rcases exists_descent_step hne with ⟨j, ⟨_, hlow, hnorm⟩ | ⟨_, hraise, hnorm⟩⟩
      · have hdom_sub : IsDominant (lowerWt j lam) := (isDominant_lower_iff hlam j).mpr hlow
        have hmem := hclosed.1 _ (stepClosed_mem_of_norm hclosed hzero n _ (by omega) hdom_sub)
          hdom_sub j (canRaise_lowerWt_aux hlam j)
        rwa [raiseWt_lowerWt] at hmem
      · have hdom_sub : IsDominant (raiseWt j lam) := (isDominant_raise_iff hlam j).mpr hraise
        have hmem := hclosed.2 _ (stepClosed_mem_of_norm hclosed hzero n _ (by omega) hdom_sub)
          hdom_sub j (canLower_raiseWt_aux hlam j)
        rwa [lowerWt_raiseWt] at hmem

private lemma stepClosed_zero_of_norm {r : ℕ} {S : Set (Fin r → ℤ)} (hclosed : IsStepClosed S) :
    ∀ n : ℕ, ∀ lam : Fin r → ℤ, wtNorm lam = n → IsDominant lam → lam ∈ S → (0 : Fin r → ℤ) ∈ S
  | 0, lam, hn, _, hmem => by rwa [(wtNorm_eq_zero_iff lam).mp hn] at hmem
  | n + 1, lam, hn, hlam, hmem => by
      have hne : lam ≠ 0 := fun hz ↦ by
        rw [(wtNorm_eq_zero_iff lam).mpr hz] at hn
        omega
      rcases exists_descent_step hne with ⟨j, ⟨_, hlow, hnorm⟩ | ⟨_, hraise, hnorm⟩⟩
      · exact stepClosed_zero_of_norm hclosed n (lowerWt j lam) (by omega)
          ((isDominant_lower_iff hlam j).mpr hlow) (hclosed.2 lam hmem hlam j hlow)
      · exact stepClosed_zero_of_norm hclosed n (raiseWt j lam) (by omega)
          ((isDominant_raise_iff hlam j).mpr hraise) (hclosed.1 lam hmem hlam j hraise)

/-- Path-connectedness of $\Lambda_r^+$: any step-closed subset containing a dominant weight
$\lambda_0$ contains $0$ and every dominant weight $\lambda \in \Lambda_r^+$. -/
theorem stepClosed_orbit_full {r : ℕ} {S : Set (Fin r → ℤ)}
    (hclosed : IsStepClosed S) {lam₀ : Fin r → ℤ} (hdom₀ : IsDominant lam₀) (hmem₀ : lam₀ ∈ S) :
    (0 : Fin r → ℤ) ∈ S ∧ ∀ lam : Fin r → ℤ, IsDominant lam → lam ∈ S := by
  have hzero : (0 : Fin r → ℤ) ∈ S :=
    stepClosed_zero_of_norm hclosed (wtNorm lam₀) lam₀ rfl hdom₀ hmem₀
  exact ⟨hzero, fun lam hlam ↦ stepClosed_mem_of_norm hclosed hzero (wtNorm lam) lam rfl hlam⟩

/-! ### 4. Lee–Zhu Transition Eigenvalues, Irreducibility, and Reducibility Hyperplanes -/

/-- Coordinate spectral anchor $a_j(r, \ell) = \frac{r + \ell}{2} - j$ over a field $K$. -/
def coordAnchor {K : Type*} [Field K] (r : ℕ) (ell : ℤ) (j : Fin r) : K :=
  ((r : K) + (ell : K)) * (2 : K)⁻¹ - (j.1 : K)

/-- Lee--Zhu raising transition formula $c_j^+(s, \ell, \lambda) = a_j(r, \ell) + \lambda_j + s$
over a field $K$. -/
def raiseEig {K : Type*} [Field K] {r : ℕ} (s : K) (ell : ℤ) (lam : Fin r → ℤ) (j : Fin r) : K :=
  s + ((r : K) + (ell : K)) * (2 : K)⁻¹ + (lam j : K) - (j.1 : K)

/-- Lee--Zhu lowering transition formula $c_j^-(s, \ell, \lambda)$ on `Fin r → ℤ` over a field $K$,
dual to `raiseEig`. -/
def lowerEig {K : Type*} [Field K] {r : ℕ} (s : K) (ell : ℤ) (lam : Fin r → ℤ) (j : Fin r) : K :=
  s - ((r : K) + (ell : K)) * (2 : K)⁻¹ + 1 - (lam j : K) + (j.1 : K)

/-- Raising transition eigenvalue attached to an explicit `RootStep` record. -/
def stepEigenval {K : Type*} [Field K] {r : ℕ} (s : K) (ell : ℤ) (st : RootStep r) : K :=
  raiseEig s ell st.srcWt st.coordIdx

/-- Expression of `raiseEig` via `coordAnchor` and reverse-step adjoint identity with `lowerEig`. -/
theorem raiseEig_anchor_adj {K : Type*} [Field K] {r : ℕ} (s : K) (ell : ℤ)
    (lam : Fin r → ℤ) (j : Fin r) :
    raiseEig s ell lam j = coordAnchor r ell j + (lam j : K) + s ∧
      lowerEig (-s) ell (raiseWt j lam) j = -raiseEig s ell lam j := by
  refine ⟨by unfold raiseEig coordAnchor
             ring, ?_⟩
  unfold lowerEig raiseEig
  rw [raiseWt_self_eq]
  push_cast
  ring

/-- Equivalence of `lowerEig` with the conjugate-shifted Lee--Zhu formula and contragredient
duality `raiseEig s (-ell) (dualWt lam) j.rev` over characteristic-zero fields. -/
theorem lowerEig_dual_symm {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (s : K) (ell : ℤ) (lam : Fin r → ℤ) (j : Fin r) :
    lowerEig s ell lam j =
        s + ((r : K) - (ell : K)) * (2 : K)⁻¹ - (lam j : K) + (j.1 : K) - ((r : K) - 1) ∧
      lowerEig s ell lam j = raiseEig s (-ell) (dualWt lam) j.rev := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hconj : lowerEig s ell lam j =
      s + ((r : K) - (ell : K)) * (2 : K)⁻¹ - (lam j : K) + (j.1 : K) - ((r : K) - 1) := by
    unfold lowerEig
    field_simp
    ring
  refine ⟨hconj, ?_⟩
  rw [hconj]
  unfold raiseEig dualWt
  have hnat : j.rev.1 + j.1 + 1 = r := by
    rw [Fin.val_rev]
    omega
  have hcast : ((j.rev.1 + j.1 + 1 : ℕ) : K) = (r : K) := congrArg Nat.cast hnat
  push_cast at hcast
  rw [Fin.rev_rev, show (j.rev.1 : K) = (r : K) - 1 - (j.1 : K) by linear_combination hcast]
  push_cast
  ring

/-- Combinatorial closure predicate on `Set (Fin r → ℤ)` modeling submodule $K$-type support via
nonvanishing `raiseEig` and `lowerEig` transitions. -/
def IsSubmodSupp {K : Type*} [Field K] {r : ℕ} (s : K) (ell : ℤ) (S : Set (Fin r → ℤ)) : Prop :=
  (∀ lam ∈ S, IsDominant lam) ∧
    (∀ lam ∈ S, ∀ j : Fin r, CanRaise j lam → raiseEig s ell lam j ≠ 0 → raiseWt j lam ∈ S) ∧
    (∀ lam ∈ S, ∀ j : Fin r, CanLower j lam → lowerEig s ell lam j ≠ 0 → lowerWt j lam ∈ S)

/-- Generic parameter condition requiring all admissible transition eigenvalues to be nonzero. -/
def IsGenericParam {K : Type*} [Field K] {r : ℕ} (s : K) (ell : ℤ) : Prop :=
  ∀ lam : Fin r → ℤ, IsDominant lam →
    (∀ j : Fin r, CanRaise j lam → raiseEig s ell lam j ≠ 0) ∧
      (∀ j : Fin r, CanLower j lam → lowerEig s ell lam j ≠ 0)

/-- Combinatorial irreducibility predicate asserting that the only subsets of `Fin r → ℤ`
satisfying `IsSubmodSupp s ell` are $\emptyset$ and the dominant cone $\Lambda_r^+$. -/
def IsIrredSeries {K : Type*} [Field K] (r : ℕ) (s : K) (ell : ℤ) : Prop :=
  ∀ S : Set (Fin r → ℤ), IsSubmodSupp s ell S → S = ∅ ∨ S = {lam : Fin r → ℤ | IsDominant lam}

/-- The full dominant cone $\Lambda_r^+$ is a valid submodule support for every $(s, \ell)$. -/
theorem isSubmodSupp_full {K : Type*} [Field K] {r : ℕ} (s : K) (ell : ℤ) :
    IsSubmodSupp s ell {lam : Fin r → ℤ | IsDominant lam} :=
  ⟨fun _ h ↦ h, fun _ hdom j hcan _ ↦ (isDominant_raise_iff hdom j).mpr hcan,
    fun _ hdom j hcan _ ↦ (isDominant_lower_iff hdom j).mpr hcan⟩

/-- Under `IsGenericParam s ell`, the combinatorial irreducibility predicate `IsIrredSeries`
holds on $\Lambda_r^+$. -/
theorem generic_irred_submod {K : Type*} [Field K] {r : ℕ} {s : K} {ell : ℤ}
    (hgen : IsGenericParam (r := r) s ell) : IsIrredSeries r s ell := by
  intro S hsupp
  classical
  by_cases hne : S = ∅
  · exact Or.inl hne
  · rcases Set.nonempty_iff_ne_empty.mpr hne with ⟨lam₀, hlam₀⟩
    have hclosed : IsStepClosed S :=
      ⟨fun lam hmem hdom j hcan ↦ hsupp.2.1 lam hmem j hcan ((hgen lam hdom).1 j hcan),
        fun lam hmem hdom j hcan ↦ hsupp.2.2 lam hmem j hcan ((hgen lam hdom).2 j hcan)⟩
    have horb := stepClosed_orbit_full hclosed (hsupp.1 lam₀ hlam₀) hlam₀
    exact Or.inr (Set.ext fun lam ↦ ⟨fun h ↦ hsupp.1 lam h, fun h ↦ horb.2 lam h⟩)

/-- Nonresonance $2s + r + \ell \notin 2\mathbb{Z}$ implies `IsGenericParam` over $K$. -/
theorem generic_of_not_even {K : Type*} [Field K] [CharZero K] {r : ℕ}
    {s : K} {ell : ℤ} (hnonres : ∀ k : ℤ, 2 * s + (r : K) + (ell : K) ≠ 2 * (k : K)) :
    IsGenericParam (r := r) s ell := by
  intro lam _
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  refine ⟨fun j _ heq ↦ hnonres ((j.1 : ℤ) - lam j) ?_,
    fun j _ heq ↦ hnonres ((r : ℤ) + ell - 1 + lam j - (j.1 : ℤ)) ?_⟩
  · unfold raiseEig at heq
    have hmul : 2 * (s + ((r : K) + (ell : K)) * (2 : K)⁻¹ + (lam j : K) - (j.1 : K)) = 0 :=
      mul_eq_zero_of_right 2 heq
    push_cast
    field_simp at hmul
    linear_combination hmul
  · unfold lowerEig at heq
    have hmul : 2 * (s - ((r : K) + (ell : K)) * (2 : K)⁻¹ + 1 - (lam j : K) + (j.1 : K)) = 0 :=
      mul_eq_zero_of_right 2 heq
    push_cast
    field_simp at hmul
    linear_combination hmul

/-- Lower barrier chamber $\{\lambda \in \Lambda_r^+ \mid \lambda_0 \le -k\}$ cut out when the
raising transition at $j = 0$ vanishes on $2s + r + \ell = 2k$. -/
def lowerChamber (r : ℕ) (k : ℤ) : Set (Fin r → ℤ) :=
  {lam : Fin r → ℤ | IsDominant lam ∧ ∀ i : Fin r, i.1 = 0 → lam i ≤ -k}

/-- On $2s + r + \ell = 2k$ with $r \ge 2$, `lowerChamber r k` is a proper nonempty
`IsSubmodSupp s ell` subset of $\Lambda_r^+$. -/
theorem isSubmodSupp_lower {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (hr : 2 ≤ r) {s : K} {ell k : ℤ} (hres : 2 * s + (r : K) + (ell : K) = 2 * (k : K)) :
    IsSubmodSupp s ell (lowerChamber r k) ∧ lowerChamber r k ≠ ∅ ∧
      lowerChamber r k ≠ {lam : Fin r → ℤ | IsDominant lam} := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  refine ⟨⟨fun _ h ↦ h.1, fun lam hmem j hcan hne ↦ ?_, fun lam hmem j hcan _ ↦ ?_⟩,
    Set.nonempty_iff_ne_empty.mp ⟨fun _ ↦ -k, isDominant_const r (-k), fun _ _ ↦ le_rfl⟩, ?_⟩
  · refine ⟨(isDominant_raise_iff hmem.1 j).mpr hcan, fun i hi ↦ ?_⟩
    by_cases hij : i = j
    · subst hij
      have hbound : lam i ≤ -k := hmem.2 i hi
      by_cases hlt : lam i < -k
      · rw [raiseWt_self_eq]
        omega
      · exfalso
        have heq_lam : lam i = -k := by omega
        apply hne
        unfold raiseEig
        rw [hi, heq_lam]
        push_cast
        field_simp
        linear_combination hres
    · rw [raiseWt_ne_eq hij]
      exact hmem.2 i hi
  · refine ⟨(isDominant_lower_iff hmem.1 j).mpr hcan, fun i hi ↦ ?_⟩
    have hbound : lam i ≤ -k := hmem.2 i hi
    dsimp [lowerWt]
    split_ifs
    · omega
    · exact hbound
  · intro heq
    have hw : (fun _ : Fin r ↦ 1 - k) ∈ {lam : Fin r → ℤ | IsDominant lam} :=
      isDominant_const r (1 - k)
    rw [← heq] at hw
    have h0 : (1 : ℤ) - k ≤ -k := hw.2 ⟨0, by omega⟩ rfl
    omega

/-- Lee--Zhu combinatorial irreducibility criterion for $r \ge 2$: `IsIrredSeries r s ell` holds
if and only if $2s + r + \ell \notin 2\mathbb{Z}$. -/
theorem irred_iff_nonresonant {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (hr : 2 ≤ r) (s : K) (ell : ℤ) :
    IsIrredSeries r s ell ↔ ∀ k : ℤ, 2 * s + (r : K) + (ell : K) ≠ 2 * (k : K) := by
  refine ⟨fun hirr k hres ↦ ?_, fun hnonres ↦ generic_irred_submod (generic_of_not_even hnonres)⟩
  have hlow := isSubmodSupp_lower hr hres
  exact (hirr (lowerChamber r k) hlow.1).elim hlow.2.1 hlow.2.2

/-- At an integer point $s = m \in \mathbb{Z}$ with $r \ge 2$, `¬ IsIrredSeries r (m : K) ell`
holds if and only if $r + \ell$ is even. -/
theorem reducible_int_iff_even {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (hr : 2 ≤ r) (m ell : ℤ) : ¬ IsIrredSeries r (m : K) ell ↔ Even ((r : ℤ) + ell) := by
  rw [irred_iff_nonresonant hr]
  push Not
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨d, hd⟩ ↦ ⟨m + d, ?_⟩⟩
  · have hcast : ((2 * m + (r : ℤ) + ell : ℤ) : K) = ((2 * k : ℤ) : K) := by
      push_cast
      exact hk
    have hint : 2 * m + (r : ℤ) + ell = 2 * k := Int.cast_injective hcast
    exact ⟨k - m, by omega⟩
  · have hcast : ((2 * m + (r : ℤ) + ell : ℤ) : K) = ((2 * (m + d) : ℤ) : K) :=
      congrArg Int.cast (by omega : 2 * m + (r : ℤ) + ell = 2 * (m + d))
    push_cast at hcast ⊢
    exact hcast

/-- Explicit integer half-sum resonance witness when $r + \ell$ is even, guarded by `Even`. -/
theorem even_resonance_witness {K : Type*} [Field K] {r : ℕ} {m ell : ℤ}
    (heven : Even ((r : ℤ) + ell)) :
    2 * (m : K) + (r : K) + (ell : K) = 2 * ((m + ((r : ℤ) + ell) / 2 : ℤ) : K) := by
  rcases heven with ⟨d, hd⟩
  rw [show ((r : ℤ) + ell) / 2 = d by omega]
  have hcast : ((2 * m + ((r : ℤ) + ell) : ℤ) : K) = ((2 * (m + d) : ℤ) : K) :=
    congrArg Int.cast (by omega : 2 * m + ((r : ℤ) + ell) = 2 * (m + d))
  push_cast at hcast ⊢
  linear_combination hcast

/-- At a half-integer point $s = m + \frac{1}{2}$ with $r \ge 2$, `¬ IsIrredSeries r s ell`
holds if and only if $r + \ell$ is odd. -/
theorem reducible_half_iff_odd {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (hr : 2 ≤ r) (m ell : ℤ) :
    ¬ IsIrredSeries r ((m : K) + (2 : K)⁻¹) ell ↔ Odd ((r : ℤ) + ell) := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  rw [irred_iff_nonresonant hr]
  push Not
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨d, hd⟩ ↦ ⟨m + d + 1, ?_⟩⟩
  · have hcast : ((2 * m + 1 + (r : ℤ) + ell : ℤ) : K) = ((2 * k : ℤ) : K) := by
      push_cast
      field_simp at hk
      linear_combination hk
    have hint : 2 * m + 1 + (r : ℤ) + ell = 2 * k := Int.cast_injective hcast
    exact ⟨k - m - 1, by omega⟩
  · have hcast : ((2 * m + 1 + (r : ℤ) + ell : ℤ) : K) = ((2 * (m + d + 1) : ℤ) : K) :=
      congrArg Int.cast (by omega : 2 * m + 1 + (r : ℤ) + ell = 2 * (m + d + 1))
    push_cast at hcast ⊢
    field_simp
    linear_combination hcast

/-! ### 5. Gamma Intertwining Eigenvalues, Invariant Hermitian Forms, and Complementary Series -/

/-- Non-polar guard ensuring none of the four complex Gamma arguments at index $j$ hits a
nonpositive integer pole $-n$ ($n \in \mathbb{N}$). -/
def IsGammaSafe {r : ℕ} (s : ℂ) (ell : ℤ) (lam : Fin r → ℤ) (j : Fin r) : Prop :=
  (∀ n : ℕ, coordAnchor r ell j - s ≠ -(n : ℂ)) ∧
    (∀ n : ℕ, coordAnchor r ell j + s ≠ -(n : ℂ)) ∧
    (∀ n : ℕ, coordAnchor r ell j + (lam j : ℂ) - s ≠ -(n : ℂ)) ∧
    (∀ n : ℕ, coordAnchor r ell j + (lam j : ℂ) + s ≠ -(n : ℂ))

/-- Non-polar step guard ensuring both $\lambda$ and $\lambda + e_j$ avoid Gamma poles at $j$. -/
def IsStepSafe {r : ℕ} (s : ℂ) (ell : ℤ) (lam : Fin r → ℤ) (j : Fin r) : Prop :=
  IsGammaSafe s ell lam j ∧ IsGammaSafe s ell (raiseWt j lam) j

/-- Single-coordinate complex Gamma-ratio intertwining factor $\gamma_j(s, \ell, \lambda)$. -/
noncomputable def gammaFactor {r : ℕ} (s : ℂ) (ell : ℤ) (lam : Fin r → ℤ) (j : Fin r) : ℂ :=
  (Complex.Gamma (coordAnchor r ell j + (lam j : ℂ) - s) *
      Complex.Gamma (coordAnchor r ell j + s)) /
    (Complex.Gamma (coordAnchor r ell j - s) *
      Complex.Gamma (coordAnchor r ell j + (lam j : ℂ) + s))

/-- Normalized complex intertwining eigenvalue $\prod_{j=0}^{r-1} \gamma_j(s, \ell, \lambda)$. -/
noncomputable def gammaEig {r : ℕ} (s : ℂ) (ell : ℤ) (lam : Fin r → ℤ) : ℂ :=
  ∏ j : Fin r, gammaFactor s ell lam j

/-- Whenever $\mathrm{Im}(s) \ne 0$, both `IsGammaSafe` and `IsStepSafe` hold unconditionally. -/
theorem isStepSafe_of_im_ne {r : ℕ} {s : ℂ} (hs : s.im ≠ 0)
    (ell : ℤ) (lam : Fin r → ℤ) (j : Fin r) :
    IsGammaSafe s ell lam j ∧ IsStepSafe s ell lam j := by
  have hanc_im : (coordAnchor (K := ℂ) r ell j).im = 0 := by
    unfold coordAnchor
    have hcast :
        (((r : ℂ) + (ell : ℂ)) * (2 : ℂ)⁻¹ - (j.1 : ℂ)) =
          ((((r : ℝ) + (ell : ℝ)) * (2 : ℝ)⁻¹ - (j.1 : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.ofReal_im]
  have hq : ∀ q : ℤ, ∀ n : ℕ,
      coordAnchor r ell j + (q : ℂ) - s ≠ -(n : ℂ) ∧
        coordAnchor r ell j + (q : ℂ) + s ≠ -(n : ℂ) := by
    intro q n
    refine ⟨fun h ↦ hs ?_, fun h ↦ hs ?_⟩
    · simpa [hanc_im] using congrArg Complex.im h
    · simpa [hanc_im] using congrArg Complex.im h
  have hsafe : ∀ mu : Fin r → ℤ, IsGammaSafe s ell mu j := fun mu ↦
    ⟨fun n ↦ by simpa using (hq 0 n).1, fun n ↦ by simpa using (hq 0 n).2,
      fun n ↦ (hq (mu j) n).1, fun n ↦ (hq (mu j) n).2⟩
  exact ⟨hsafe lam, ⟨hsafe lam, hsafe (raiseWt j lam)⟩⟩

/-- At the trivial weight $\lambda = 0$, `gammaEig s ell 0` equals $1$ under `IsGammaSafe`. -/
theorem gammaEig_zero_wt {r : ℕ} {s : ℂ} {ell : ℤ}
    (hsafe : ∀ j : Fin r, IsGammaSafe s ell (0 : Fin r → ℤ) j) :
    gammaEig s ell (0 : Fin r → ℤ) = 1 := by
  unfold gammaEig gammaFactor
  refine Finset.prod_eq_one fun j _ ↦ ?_
  have hgm : Complex.Gamma (coordAnchor r ell j - s) ≠ 0 := Complex.Gamma_ne_zero (hsafe j).1
  have hgp : Complex.Gamma (coordAnchor r ell j + s) ≠ 0 := Complex.Gamma_ne_zero (hsafe j).2.1
  simp only [Pi.zero_apply, Int.cast_zero, add_zero]
  rw [mul_comm (Complex.Gamma (coordAnchor r ell j - s))]
  exact div_self (mul_ne_zero hgp hgm)

/-- Recurrence identity for `gammaEig` under a raising step $\lambda \mapsto \lambda + e_j$ with
explicit `IsStepSafe` non-polar guards. -/
theorem gammaEig_raiseWt {r : ℕ} {s : ℂ} {ell : ℤ} {lam : Fin r → ℤ} {j : Fin r}
    (hstep : IsStepSafe s ell lam j) :
    raiseEig s ell lam j ≠ 0 ∧
      gammaFactor s ell (raiseWt j lam) j =
        (raiseEig (-s) ell lam j / raiseEig s ell lam j) * gammaFactor s ell lam j ∧
      gammaEig s ell (raiseWt j lam) =
        (raiseEig (-s) ell lam j / raiseEig s ell lam j) * gammaEig s ell lam := by
  have hzm : coordAnchor r ell j + (lam j : ℂ) - s ≠ 0 := by simpa using hstep.1.2.2.1 0
  have hzp : coordAnchor r ell j + (lam j : ℂ) + s ≠ 0 := by simpa using hstep.1.2.2.2 0
  have hreig_p : raiseEig s ell lam j = coordAnchor r ell j + (lam j : ℂ) + s :=
    (raiseEig_anchor_adj s ell lam j).1
  have hreig_m : raiseEig (-s) ell lam j = coordAnchor r ell j + (lam j : ℂ) - s := by
    rw [(raiseEig_anchor_adj (-s) ell lam j).1]
    ring
  have hfac_eq : gammaFactor s ell (raiseWt j lam) j =
      (raiseEig (-s) ell lam j / raiseEig s ell lam j) * gammaFactor s ell lam j := by
    unfold gammaFactor
    rw [raiseWt_self_eq, Int.cast_add, Int.cast_one, hreig_m, hreig_p]
    rw [show coordAnchor r ell j + ((lam j : ℂ) + 1) - s =
          (coordAnchor r ell j + (lam j : ℂ) - s) + 1 by ring,
      show coordAnchor r ell j + ((lam j : ℂ) + 1) + s =
          (coordAnchor r ell j + (lam j : ℂ) + s) + 1 by ring,
      Complex.Gamma_add_one _ hzm, Complex.Gamma_add_one _ hzp]
    have hg_am : Complex.Gamma (coordAnchor r ell j - s) ≠ 0 := Complex.Gamma_ne_zero hstep.1.1
    have hg_zp : Complex.Gamma (coordAnchor r ell j + (lam j : ℂ) + s) ≠ 0 :=
      Complex.Gamma_ne_zero hstep.1.2.2.2
    field_simp
  refine ⟨by rwa [hreig_p], hfac_eq, ?_⟩
  unfold gammaEig
  rw [← Finset.mul_prod_erase Finset.univ (gammaFactor s ell (raiseWt j lam)) (Finset.mem_univ j)]
  rw [← Finset.mul_prod_erase Finset.univ (gammaFactor s ell lam) (Finset.mem_univ j), hfac_eq]
  have hrest : (∏ i ∈ Finset.univ.erase j, gammaFactor s ell (raiseWt j lam) i) =
      ∏ i ∈ Finset.univ.erase j, gammaFactor s ell lam i :=
    Finset.prod_congr rfl fun i hi ↦ by
      unfold gammaFactor
      rw [raiseWt_ne_eq (Finset.ne_of_mem_erase hi)]
  rw [hrest, mul_assoc]

/-- Real raising Hermitian step ratio $c_j^+(-s, \ell, \lambda) / c_j^+(s, \ell, \lambda)$. -/
noncomputable def hermRatio {r : ℕ} (s : ℝ) (ell : ℤ) (lam : Fin r → ℤ) (j : Fin r) : ℝ :=
  raiseEig (-s) ell lam j / raiseEig s ell lam j

/-- Real lowering Hermitian step ratio $c_j^-(-s, \ell, \lambda) / c_j^-(s, \ell, \lambda)$. -/
noncomputable def hermLowRatio {r : ℕ} (s : ℝ) (ell : ℤ) (lam : Fin r → ℤ) (j : Fin r) : ℝ :=
  lowerEig (-s) ell lam j / lowerEig s ell lam j

/-- Reciprocity between raising and reverse lowering Hermitian form step ratios. -/
theorem hermRatio_reciprocal {r : ℕ} {s : ℝ} {ell : ℤ} {lam : Fin r → ℤ} {j : Fin r}
    (hp : raiseEig s ell lam j ≠ 0) (hm : raiseEig (-s) ell lam j ≠ 0) :
    hermLowRatio s ell (raiseWt j lam) j * hermRatio s ell lam j = 1 := by
  unfold hermLowRatio hermRatio
  have h1 : lowerEig (-s) ell (raiseWt j lam) j = -raiseEig s ell lam j :=
    (raiseEig_anchor_adj s ell lam j).2
  have h2 : lowerEig s ell (raiseWt j lam) j = -raiseEig (-s) ell lam j := by
    simpa using (raiseEig_anchor_adj (-s) ell lam j).2
  rw [h1, h2]
  field_simp

/-- Recurrence predicate on real-valued functions `H : (Fin r → ℤ) → ℝ` encoding the division-free
Lee--Zhu transition relation for invariant Hermitian forms on $\Lambda_r^+$. -/
def IsInvForm {r : ℕ} (s : ℝ) (ell : ℤ) (H : (Fin r → ℤ) → ℝ) : Prop :=
  ∀ lam : Fin r → ℤ, IsDominant lam → ∀ j : Fin r, CanRaise j lam →
    raiseEig s ell lam j * H (raiseWt j lam) = raiseEig (-s) ell lam j * H lam

/-- Odd-parity complementary series spectral strip condition $r + \ell \in 2\mathbb{Z} + 1$ and
$|s| < \frac{1}{2}$. -/
def IsCompStrip (r : ℕ) (s : ℝ) (ell : ℤ) : Prop :=
  Odd ((r : ℤ) + ell) ∧ |s| < (2 : ℝ)⁻¹

/-- Explicit real Gamma-product formula for the normalized invariant Hermitian form on the
complementary series strip. -/
noncomputable def compSeriesForm {r : ℕ} (s : ℝ) (ell : ℤ) (lam : Fin r → ℤ) : ℝ :=
  ∏ j : Fin r,
    (Real.Gamma (coordAnchor r ell j + (lam j : ℝ) - s) *
        Real.Gamma (coordAnchor r ell j + s)) /
      (Real.Gamma (coordAnchor r ell j - s) *
        Real.Gamma (coordAnchor r ell j + (lam j : ℝ) + s))

private lemma odd_anchor_half_int {r : ℕ} {ell d : ℤ} (hd : (r : ℤ) + ell = 2 * d + 1)
    (q : ℤ) (j : Fin r) :
    coordAnchor (K := ℝ) r ell j + (q : ℝ) = ((d + q - (j.1 : ℤ) : ℤ) : ℝ) + (2 : ℝ)⁻¹ := by
  unfold coordAnchor
  have h1 : (((r : ℤ) + ell : ℤ) : ℝ) = ((2 * d + 1 : ℤ) : ℝ) := congrArg Int.cast hd
  push_cast at h1 ⊢
  linear_combination (2 : ℝ)⁻¹ * h1

private lemma odd_strip_nonpolar {r : ℕ} {s : ℝ} {ell : ℤ} (hstrip : IsCompStrip r s ell)
    (q : ℤ) (j : Fin r) (n : ℕ) :
    coordAnchor (K := ℝ) r ell j + (q : ℝ) - s ≠ -(n : ℝ) ∧
      coordAnchor (K := ℝ) r ell j + (q : ℝ) + s ≠ -(n : ℝ) := by
  rcases hstrip with ⟨⟨d, hd⟩, hs⟩
  have habs := abs_lt.mp hs
  rw [odd_anchor_half_int hd q j]
  set p : ℤ := d + q - (j.1 : ℤ) + (n : ℤ)
  have hp_eq : ((d + q - (j.1 : ℤ) : ℤ) : ℝ) + (n : ℝ) = (p : ℝ) := by
    dsimp [p]
    push_cast
    ring
  by_cases hp0 : 0 ≤ p
  · have hpr : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp0
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · have hpr : (p : ℝ) ≤ -1 := by exact_mod_cast (by omega : p ≤ -1)
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- On `IsCompStrip r s ell`, all raising eigenvalues are nonzero and every elementary Hermitian
step ratio `hermRatio s ell lam j` is strictly positive. -/
theorem hermRatio_pos_strip {r : ℕ} {s : ℝ} {ell : ℤ} (hstrip : IsCompStrip r s ell)
    (lam : Fin r → ℤ) (j : Fin r) :
    raiseEig s ell lam j ≠ 0 ∧ raiseEig (-s) ell lam j ≠ 0 ∧ 0 < hermRatio s ell lam j := by
  rcases hstrip with ⟨⟨d, hd⟩, hs⟩
  have habs := abs_lt.mp hs
  have hreig : ∀ t : ℝ, raiseEig t ell lam j =
      ((d + lam j - (j.1 : ℤ) : ℤ) : ℝ) + (2 : ℝ)⁻¹ + t := fun t ↦ by
    rw [(raiseEig_anchor_adj t ell lam j).1, odd_anchor_half_int hd (lam j) j]
  unfold hermRatio
  rw [hreig s, hreig (-s)]
  set p : ℤ := d + lam j - (j.1 : ℤ)
  by_cases hp0 : 0 ≤ p
  · have hpr : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp0
    exact ⟨by linarith, by linarith, div_pos (by linarith) (by linarith)⟩
  · have hpr : (p : ℝ) ≤ -1 := by exact_mod_cast (by omega : p ≤ -1)
    exact ⟨by linarith, by linarith, div_pos_of_neg_of_neg (by linarith) (by linarith)⟩

/-- On `IsCompStrip r s ell`, `compSeriesForm s ell` satisfies `IsInvForm` and equals $1$ at $0$. -/
theorem compForm_isInvForm {r : ℕ} {s : ℝ} {ell : ℤ} (hstrip : IsCompStrip r s ell) :
    IsInvForm (r := r) s ell (compSeriesForm (r := r) s ell) ∧
      compSeriesForm (r := r) s ell 0 = 1 := by
  have hz : compSeriesForm (r := r) s ell 0 = 1 := by
    unfold compSeriesForm
    refine Finset.prod_eq_one fun j _ ↦ ?_
    have hgm := Real.Gamma_ne_zero fun n ↦ by simpa using (odd_strip_nonpolar hstrip 0 j n).1
    have hgp := Real.Gamma_ne_zero fun n ↦ by simpa using (odd_strip_nonpolar hstrip 0 j n).2
    simp only [Pi.zero_apply, Int.cast_zero, add_zero]
    rw [mul_comm (Real.Gamma (coordAnchor r ell j - s))]
    exact div_self (mul_ne_zero hgp hgm)
  refine ⟨fun lam _ j _ ↦ ?_, hz⟩
  have hzm : coordAnchor (K := ℝ) r ell j + (lam j : ℝ) - s ≠ 0 := by
    simpa using (odd_strip_nonpolar hstrip (lam j) j 0).1
  have hzp : coordAnchor (K := ℝ) r ell j + (lam j : ℝ) + s ≠ 0 := by
    simpa using (odd_strip_nonpolar hstrip (lam j) j 0).2
  have hg_am := Real.Gamma_ne_zero fun n ↦ by simpa using (odd_strip_nonpolar hstrip 0 j n).1
  have hg_zp := Real.Gamma_ne_zero fun n ↦ (odd_strip_nonpolar hstrip (lam j) j n).2
  let fac (mu : Fin r → ℤ) (i : Fin r) : ℝ :=
    (Real.Gamma (coordAnchor r ell i + (mu i : ℝ) - s) * Real.Gamma (coordAnchor r ell i + s)) /
      (Real.Gamma (coordAnchor r ell i - s) * Real.Gamma (coordAnchor r ell i + (mu i : ℝ) + s))
  change raiseEig s ell lam j * ∏ i : Fin r, fac (raiseWt j lam) i =
    raiseEig (-s) ell lam j * ∏ i : Fin r, fac lam i
  rw [← Finset.mul_prod_erase Finset.univ (fac (raiseWt j lam)) (Finset.mem_univ j)]
  rw [← Finset.mul_prod_erase Finset.univ (fac lam) (Finset.mem_univ j)]
  have hrest : (∏ i ∈ Finset.univ.erase j, fac (raiseWt j lam) i) =
      ∏ i ∈ Finset.univ.erase j, fac lam i :=
    Finset.prod_congr rfl fun i hi ↦ by
      dsimp [fac]
      rw [raiseWt_ne_eq (Finset.ne_of_mem_erase hi)]
  rw [hrest]
  dsimp [fac]
  rw [raiseWt_self_eq, Int.cast_add, Int.cast_one]
  rw [show coordAnchor (K := ℝ) r ell j + ((lam j : ℝ) + 1) - s =
        (coordAnchor (K := ℝ) r ell j + (lam j : ℝ) - s) + 1 by ring,
    show coordAnchor (K := ℝ) r ell j + ((lam j : ℝ) + 1) + s =
        (coordAnchor (K := ℝ) r ell j + (lam j : ℝ) + s) + 1 by ring,
    Real.Gamma_add_one hzm, Real.Gamma_add_one hzp]
  rw [(raiseEig_anchor_adj s ell lam j).1, (raiseEig_anchor_adj (-s) ell lam j).1]
  rw [show coordAnchor (K := ℝ) r ell j + (lam j : ℝ) + -s =
        coordAnchor (K := ℝ) r ell j + (lam j : ℝ) - s by ring]
  field_simp

/-- Complementary series positivity and scalar uniqueness: under `IsCompStrip r s ell`,
`compSeriesForm s ell` is strictly positive on $\Lambda_r^+$ and spans all solutions of
`IsInvForm s ell`. -/
theorem compForm_pos_unique {r : ℕ} {s : ℝ} {ell : ℤ} (hstrip : IsCompStrip r s ell) :
    (∀ lam : Fin r → ℤ, IsDominant lam → 0 < compSeriesForm s ell lam) ∧
      ∀ H : (Fin r → ℤ) → ℝ, IsInvForm s ell H →
        ∀ lam : Fin r → ℤ, IsDominant lam → H lam = H 0 * compSeriesForm s ell lam := by
  have hc := compForm_isInvForm (r := r) hstrip
  suffices hind : ∀ n : ℕ, ∀ lam : Fin r → ℤ, wtNorm lam = n → IsDominant lam →
      0 < compSeriesForm s ell lam ∧
        ∀ H : (Fin r → ℤ) → ℝ, IsInvForm s ell H → H lam = H 0 * compSeriesForm s ell lam from
    ⟨fun lam hlam ↦ (hind (wtNorm lam) lam rfl hlam).1,
      fun H hH lam hlam ↦ (hind (wtNorm lam) lam rfl hlam).2 H hH⟩
  intro n
  induction n with
  | zero =>
      intro lam hn _
      rw [(wtNorm_eq_zero_iff lam).mp hn, hc.2]
      exact ⟨zero_lt_one, fun H _ ↦ (mul_one (H 0)).symm⟩
  | succ n ih =>
      intro lam hn hlam
      have hne : lam ≠ 0 := fun hz ↦ by
        rw [(wtNorm_eq_zero_iff lam).mpr hz] at hn
        omega
      rcases exists_descent_step hne with ⟨j, ⟨_, hlow, hnorm⟩ | ⟨_, hraise, hnorm⟩⟩
      · set mu : Fin r → ℤ := lowerWt j lam
        have hdom_mu : IsDominant mu := (isDominant_lower_iff hlam j).mpr hlow
        have hih := ih mu (by omega) hdom_mu
        have hcan_mu : CanRaise j mu := canRaise_lowerWt_aux hlam j
        have hrelC := hc.1 mu hdom_mu j hcan_mu
        rw [raiseWt_lowerWt] at hrelC
        have hrat := hermRatio_pos_strip hstrip mu j
        have hdiv : compSeriesForm s ell lam = hermRatio s ell mu j * compSeriesForm s ell mu := by
          unfold hermRatio
          have h1 := hrat.1
          field_simp
          linear_combination hrelC
        have hpos_lam : 0 < compSeriesForm s ell lam := by
          rw [hdiv]
          exact mul_pos hrat.2.2 hih.1
        refine ⟨hpos_lam, fun H hH ↦ ?_⟩
        have hrelH := hH mu hdom_mu j hcan_mu
        rw [raiseWt_lowerWt] at hrelH
        have hmul : raiseEig s ell mu j * (H lam - H 0 * compSeriesForm s ell lam) = 0 := by
          linear_combination hrelH - H 0 * hrelC + raiseEig (-s) ell mu j * hih.2 H hH
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hrat.1)
      · set mu : Fin r → ℤ := raiseWt j lam
        have hdom_mu : IsDominant mu := (isDominant_raise_iff hlam j).mpr hraise
        have hih := ih mu (by omega) hdom_mu
        have hrelC := hc.1 lam hlam j hraise
        have hrat := hermRatio_pos_strip hstrip lam j
        have hdiv : compSeriesForm s ell mu = hermRatio s ell lam j * compSeriesForm s ell lam := by
          unfold hermRatio
          have h1 := hrat.1
          field_simp
          linear_combination hrelC
        refine ⟨pos_of_mul_pos_right (by linarith [hih.1]) hrat.2.2.le, fun H hH ↦ ?_⟩
        have hrelH := hH lam hlam j hraise
        have hmul : raiseEig (-s) ell lam j * (H lam - H 0 * compSeriesForm s ell lam) = 0 := by
          linear_combination -hrelH + H 0 * hrelC + raiseEig s ell lam j * hih.2 H hH
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hrat.2.1)

/-- Sharpness beyond the odd-parity complementary series wall $|s| = \frac{1}{2}$: for $r \ge 2$
and $|s| > \frac{1}{2}$, the wall transition ratio is strictly negative and no `IsInvForm s ell`
function is positive on $\Lambda_r^+$. -/
theorem odd_wall_sharpness {r : ℕ} (hr : 2 ≤ r) {ell d : ℤ}
    (hd : (r : ℤ) + ell = 2 * d + 1) {s : ℝ} (hs : (2 : ℝ)⁻¹ < |s|) :
    raiseEig s ell (fun _ : Fin r ↦ -d) ⟨0, by omega⟩ ≠ 0 ∧
      hermRatio s ell (fun _ : Fin r ↦ -d) ⟨0, by omega⟩ < 0 ∧
      ∀ H : (Fin r → ℤ) → ℝ, IsInvForm s ell H →
        ¬ (∀ lam : Fin r → ℤ, IsDominant lam → 0 < H lam) := by
  let w : Fin r → ℤ := fun _ ↦ -d
  let j₀ : Fin r := ⟨0, by omega⟩
  have hreig : ∀ t : ℝ, raiseEig t ell w j₀ = (2 : ℝ)⁻¹ + t := fun t ↦ by
    rw [(raiseEig_anchor_adj t ell w j₀).1, odd_anchor_half_int hd (-d) j₀]
    dsimp [j₀]
    push_cast
    ring
  have habs : (2 : ℝ)⁻¹ < s ∨ (2 : ℝ)⁻¹ < -s := lt_abs.mp hs
  have hp_ne : raiseEig s ell w j₀ ≠ 0 := by
    rw [hreig s]
    rcases habs with hgt | hlt
    · linarith
    · linarith
  have hrat_neg : hermRatio s ell w j₀ < 0 := by
    unfold hermRatio
    rw [hreig s, hreig (-s)]
    rcases habs with hgt | hlt
    · exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    · exact div_neg_of_pos_of_neg (by linarith) (by linarith)
  refine ⟨hp_ne, hrat_neg, fun H hH hall ↦ ?_⟩
  have hdom_w : IsDominant w := isDominant_const r (-d)
  have hcan_w : CanRaise j₀ w := (boundary_steps_ok w).1 j₀ rfl
  have hpos_w : 0 < H w := hall w hdom_w
  have hpos_rw : 0 < H (raiseWt j₀ w) := hall _ ((isDominant_raise_iff hdom_w j₀).mpr hcan_w)
  have hrel := hH w hdom_w j₀ hcan_w
  rw [hreig s, hreig (-s)] at hrel
  rcases habs with hgt | hlt
  · linarith [mul_pos (by linarith : 0 < (2 : ℝ)⁻¹ + s) hpos_rw,
      mul_neg_of_neg_of_pos (by linarith : (2 : ℝ)⁻¹ + -s < 0) hpos_w]
  · linarith [mul_neg_of_neg_of_pos (by linarith : (2 : ℝ)⁻¹ + s < 0) hpos_rw,
      mul_pos (by linarith : 0 < (2 : ℝ)⁻¹ + -s) hpos_w]

/-- Absence of full real complementary series for even parity $r + \ell \in 2\mathbb{Z}$: for
$r \ge 2$ and any $s \in \mathbb{R} \setminus \{0\}$, no `IsInvForm s ell` function is positive
on $\Lambda_r^+$. -/
theorem even_no_pos_form {r : ℕ} (hr : 2 ≤ r) {ell : ℤ}
    (heven : Even ((r : ℤ) + ell)) {s : ℝ} (hs : s ≠ 0)
    {H : (Fin r → ℤ) → ℝ} (hform : IsInvForm s ell H) :
    ¬ (∀ lam : Fin r → ℤ, IsDominant lam → 0 < H lam) := by
  rcases heven with ⟨d, hd⟩
  let w : Fin r → ℤ := fun _ ↦ -d
  let j₀ : Fin r := ⟨0, by omega⟩
  have hdom_w : IsDominant w := isDominant_const r (-d)
  have hcan_w : CanRaise j₀ w := (boundary_steps_ok w).1 j₀ rfl
  have h1 : (((r : ℤ) + ell : ℤ) : ℝ) = ((d + d : ℤ) : ℝ) := congrArg Int.cast hd
  push_cast at h1
  have hreig : ∀ t : ℝ, raiseEig t ell w j₀ = t := fun t ↦ by
    unfold raiseEig
    dsimp [w, j₀]
    have hcast : ((r : ℝ) + (ell : ℝ)) = 2 * (d : ℝ) := by linarith
    rw [hcast]
    push_cast
    ring
  intro hall
  have hrel := hform w hdom_w j₀ hcan_w
  rw [hreig s, hreig (-s)] at hrel
  have hsum : s * (H (raiseWt j₀ w) + H w) = 0 := by linear_combination hrel
  have hzero : H (raiseWt j₀ w) + H w = 0 := (mul_eq_zero.mp hsum).resolve_left hs
  linarith [hall w hdom_w, hall _ ((isDominant_raise_iff hdom_w j₀).mpr hcan_w)]

/-! ### 6. Concrete Ground Witnesses in Genera $r = 2$ and $r = 3$ -/

/-- Non-constant dominant staircase weight $(3, -1)$ for genus $r = 2$. -/
def wtTwo : Fin 2 → ℤ := ![3, -1]

/-- Non-constant dominant staircase weight $(4, 1, -2)$ for genus $r = 3$. -/
def wtThree : Fin 3 → ℤ := ![4, 1, -2]

/-- Concrete Siegel $K_\infty$-type pair witness for genus $r = 2$ with twist $\ell = 1$. -/
def pairTwo : WeightPair 2 := ⟨![3, -1], ![2, -2], 1⟩

/-- Concrete Siegel $K_\infty$-type pair witness for genus $r = 3$ with twist $\ell = 2$. -/
def pairThree : WeightPair 3 := ⟨![5, 1, -2], ![4, 1, -3], 2⟩

/-- Admissible raising `RootStep` witness in genus $r = 2$ at nonzero index $1$. -/
def raiseStepTwo : RootStep 2 := ⟨![4, -2], ![4, -1], ⟨1, by decide⟩⟩

/-- Admissible raising `RootStep` witness in genus $r = 3$ at nonzero index $2$. -/
def raiseStepThree : RootStep 3 := ⟨![5, 2, -2], ![5, 2, -1], ⟨2, by decide⟩⟩

/-- Admissible lowering `RootStep` witness in genus $r = 2$ at nonzero index $1$. -/
def lowerStepTwo : RootStep 2 := ⟨![4, -1], ![4, -2], ⟨1, by decide⟩⟩

/-- Admissible lowering `RootStep` witness in genus $r = 3$ at nonzero index $2$. -/
def lowerStepThree : RootStep 3 := ⟨![5, 2, -1], ![5, 2, -2], ⟨2, by decide⟩⟩

/-- Concrete invertible upper-triangular $2 \times 2$ complex matrix witness for `siegelChar`. -/
def matTwo : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
  if i.1 = 0 ∧ j.1 = 0 then 2 else if i.1 = 0 ∧ j.1 = 1 then 1
  else if i.1 = 1 ∧ j.1 = 1 then Complex.I else 0

/-- Concrete invertible upper-triangular $3 \times 3$ complex matrix witness for `siegelChar`. -/
def matThree : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ if i = j then (i.1 : ℂ) + 2 else if i < j then Complex.I else 0

/-- Ground verification of dominance, Siegel pair laws, and central sums in genera $2$ and $3$. -/
theorem ground_pairs_verified :
    IsDominant wtTwo ∧ IsDominant wtThree ∧ IsSiegelPair pairTwo ∧ IsSiegelPair pairThree ∧
      pairCentralSum pairTwo + pairCentralSum pairThree = 8 := by
  have hwt2 : IsDominant wtTwo := fun i j hij ↦
    (by decide : ∀ a b : Fin 2, a ≤ b → wtTwo b ≤ wtTwo a) i j hij
  have hwt3 : IsDominant wtThree := fun i j hij ↦
    (by decide : ∀ a b : Fin 3, a ≤ b → wtThree b ≤ wtThree a) i j hij
  have hp2 : IsSiegelPair pairTwo := ⟨hwt2, fun i j hij ↦
    (by decide : ∀ a b : Fin 2, a ≤ b → pairTwo.rightWt b ≤ pairTwo.rightWt a) i j hij, by decide⟩
  have hp3 : IsSiegelPair pairThree := ⟨fun i j hij ↦
    (by decide : ∀ a b : Fin 3, a ≤ b → pairThree.leftWt b ≤ pairThree.leftWt a) i j hij,
    fun i j hij ↦
      (by decide : ∀ a b : Fin 3, a ≤ b → pairThree.rightWt b ≤ pairThree.rightWt a) i j hij,
    by decide⟩
  refine ⟨hwt2, hwt3, hp2, hp3, ?_⟩
  rw [(siegelPair_central_sum hp2).1, (siegelPair_central_sum hp3).1]
  rfl

/-- Ground verification of distinct factor weights and exact Weyl dimensions $5$, $64$, and $25$. -/
theorem ground_weyl_dims :
    pairTwo.leftWt ≠ pairTwo.rightWt ∧ pairThree.leftWt ≠ pairThree.rightWt ∧
      weylDimRatio ℚ wtTwo = 5 ∧ weylDimRatio ℚ wtThree = 64 ∧ ktypeDimRatio ℚ pairTwo = 25 := by
  have hdim2 : weylDimRatio ℚ wtTwo = 5 := by
    unfold weylDimRatio weylDimNum weylDimDen wtTwo
    rw [Fin.prod_univ_two, Fin.prod_univ_two, show Finset.Ioi (0 : Fin 2) = {1} by decide,
      show Finset.Ioi (1 : Fin 2) = ∅ by decide]
    norm_num
  have hdim3 : weylDimRatio ℚ wtThree = 64 := by
    unfold weylDimRatio weylDimNum weylDimDen wtThree
    rw [Fin.prod_univ_three, Fin.prod_univ_three, show Finset.Ioi (0 : Fin 3) = {1, 2} by decide,
      show Finset.Ioi (1 : Fin 3) = {2} by decide, show Finset.Ioi (2 : Fin 3) = ∅ by decide]
    norm_num
  refine ⟨by decide, by decide, hdim2, hdim3, ?_⟩
  rw [ktypeDimRatio_eq_sq ℚ ground_pairs_verified.2.2.1]
  change weylDimRatio ℚ wtTwo ^ 2 = 25
  rw [hdim2]
  norm_num

/-- Ground verification of all four admissible raising and lowering `RootStep` witnesses. -/
theorem ground_steps_verified :
    IsRaiseStep raiseStepTwo ∧ IsRaiseStep raiseStepThree ∧
      IsLowerStep lowerStepTwo ∧ IsLowerStep lowerStepThree ∧
      stepEigenval (0 : ℚ) 1 raiseStepTwo ≠ 0 := by
  refine ⟨⟨fun i j hij ↦ (by decide : ∀ a b : Fin 2, a ≤ b → raiseStepTwo.srcWt b ≤
      raiseStepTwo.srcWt a) i j hij, fun _ ↦ (by decide : (-2 : ℤ) < 4), by decide⟩,
    ⟨fun i j hij ↦ (by decide : ∀ a b : Fin 3, a ≤ b → raiseStepThree.srcWt b ≤
      raiseStepThree.srcWt a) i j hij, fun _ ↦ (by decide : (-2 : ℤ) < 2), by decide⟩,
    ⟨fun i j hij ↦ (by decide : ∀ a b : Fin 2, a ≤ b → lowerStepTwo.srcWt b ≤
      lowerStepTwo.srcWt a) i j hij, fun hlt ↦ absurd hlt (by decide), by decide⟩,
    ⟨fun i j hij ↦ (by decide : ∀ a b : Fin 3, a ≤ b → lowerStepThree.srcWt b ≤
      lowerStepThree.srcWt a) i j hij, fun hlt ↦ absurd hlt (by decide), by decide⟩, ?_⟩
  unfold stepEigenval raiseEig raiseStepTwo
  norm_num

/-- Ground verification of nonvanishing determinants, Siegel characters, `IsCompStrip`, and
complementary series positivity at $s = 1/4$, $\ell = 1$ in genus $r = 2$. -/
theorem ground_siegel_unitary :
    matTwo.det ≠ 0 ∧ matThree.det ≠ 0 ∧ siegelChar 0 1 matTwo ≠ 0 ∧
      IsCompStrip 2 (4 : ℝ)⁻¹ 1 ∧ 0 < compSeriesForm (4 : ℝ)⁻¹ 1 wtTwo := by
  have hdet2 : matTwo.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    dsimp [matTwo]
    simp [Complex.I_ne_zero]
  have hdet3 : matThree.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    dsimp [matThree]
    norm_num
  have hstrip : IsCompStrip 2 (4 : ℝ)⁻¹ 1 := ⟨⟨1, by ring⟩, by norm_num⟩
  exact ⟨hdet2, hdet3, (norm_siegelChar hdet2 0 1).1, hstrip,
    (compForm_pos_unique hstrip).1 wtTwo ground_pairs_verified.1⟩

/-- Ground witness verifying `IsGenericParam`, `IsIrredSeries`, `weylDimNum`, and `mkSiegelPair`. -/
theorem ground_generic_irred :
    IsGenericParam (r := 2) (0 : ℚ) 1 ∧ IsIrredSeries 2 (0 : ℚ) 1 ∧
      siegelChar 0 2 matThree ≠ 0 ∧ mkSiegelPair 1 wtTwo = pairTwo ∧
      weylDimNum ℚ wtThree = 128 := by
  have hgen : IsGenericParam (r := 2) (0 : ℚ) 1 := generic_of_not_even fun k hk ↦ by
    have hcast : ((3 : ℤ) : ℚ) = ((2 * k : ℤ) : ℚ) := by
      push_cast
      linear_combination hk
    have hint : (3 : ℤ) = 2 * k := Int.cast_injective hcast
    omega
  have hnum3 : weylDimNum ℚ wtThree = 128 := by
    unfold weylDimNum wtThree
    rw [Fin.prod_univ_three, show Finset.Ioi (0 : Fin 3) = {1, 2} by decide,
      show Finset.Ioi (1 : Fin 3) = {2} by decide, show Finset.Ioi (2 : Fin 3) = ∅ by decide]
    norm_num
  exact ⟨hgen, generic_irred_submod hgen, (norm_siegelChar ground_siegel_unitary.2.1 0 2).1,
    WeightPair.ext rfl (by decide) rfl, hnum3⟩

/-- Ground field-projection checks on twists, distinct step endpoints, and nonzero step indices. -/
theorem ground_step_fields :
    pairTwo.twistExp + pairThree.twistExp = 3 ∧
      raiseStepTwo.srcWt ≠ raiseStepTwo.dstWt ∧
      raiseStepThree.srcWt ≠ raiseStepThree.dstWt ∧
      raiseStepTwo.coordIdx.1 + lowerStepThree.coordIdx.1 = 3 :=
  ⟨rfl, by decide, by decide, rfl⟩

/-- Standalone ground producer certifying `IsInvForm` at $s = 1/4$, $\ell = 1$ in genus $r = 2$. -/
theorem ground_invForm_two :
    IsInvForm (r := 2) (4 : ℝ)⁻¹ 1 (compSeriesForm (r := 2) (4 : ℝ)⁻¹ 1) :=
  (compForm_isInvForm ground_siegel_unitary.2.2.2.1).1

end RepresentationTheory.RealReductive.DegenerateKtypeLattice
