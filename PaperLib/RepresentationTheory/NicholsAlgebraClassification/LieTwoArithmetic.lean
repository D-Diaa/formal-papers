module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.KthulhuConjugacy
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Projectivization.PSL.Simple

/-!
# Rank-One Lie Arithmetic, Tetrahedral $3$-Cycles, and Projective Element Orders

Under standard Lean axioms, group-theoretic and finite-field arithmetic supporting the
classification of
finite-dimensional Nichols algebras over $\mathrm{SL}_2(q)$, $\mathrm{PSL}_2(q)$, and alternating
groups $\mathfrak{A}_n$:

- **Rank-one Lie collapse field parameters**: `NicholsAlgebra.IsLieTwoCollapseFieldParam`
  ($q = p^m \ge 4$), equivalence with $4 \le p^m$, concrete positive and negative witnesses,
  simplicity of $\mathrm{PSL}_2(\mathbb{F}_{p^m})$ for valid parameters, and non-commutativity of
  $\mathrm{PSL}_2(R)$ over any nontrivial integral domain.
- **Tetrahedral $3$-cycle in $\mathfrak{A}_4$**: `NicholsAlgebra.alt4ThreeCycle`, order $3$,
  $3$-unipotence, non-reality ($\sigma^{-1} \notin \mathcal{O}_\sigma^{\mathfrak{A}_4}$), and exact
  conjugacy-class cardinality $4$.
- **Central-kernel $\mathrm{SL}_2$ structure**: $p$-regularity of central elements in
  characteristic $p$, nontriviality of images of nontrivial $p$-unipotent elements under
  central-kernel homomorphisms $\varphi : \mathrm{SL}_2(R) \to^* G$, kernel dichotomy
  ($\ker \varphi = \bot$ or $\ker \varphi = Z(\mathrm{SL}_2(R))$), and explicit compatible
  isomorphisms $\mathrm{SL}_2(R) \simeq^* \mathrm{im}(\varphi)$ or
  $\mathrm{PSL}_2(R) \simeq^* \mathrm{im}(\varphi)$.
- **Cayley–Hamilton element-order arithmetic and real odd-order witnesses**: absence of elements of
  even order $\ge 4$ in $\mathrm{PSL}_2(\mathbb{F}_5)$, exact order $4$ for every element of even
  order $\ge 4$ in $\mathrm{PSL}_2(\mathbb{F}_7)$, and concrete real odd-order witnesses in
  $\mathfrak{A}_5$, $\mathrm{PSL}_2(\mathbb{F}_5)$, and $\mathrm{PSL}_2(\mathbb{F}_7)$.

## Main declarations

- **Field parameters & simplicity**: `NicholsAlgebra.IsLieTwoCollapseFieldParam`,
  `NicholsAlgebra.IsLieTwoCollapseFieldParam.four_le`,
  `NicholsAlgebra.isLieTwoCollapseFieldParam_iff_four_le`,
  `NicholsAlgebra.isSimpleGroup_psl2_of_isLieTwoCollapseFieldParam`,
  `NicholsAlgebra.not_isMulCommutative_psl2`.
- **Tetrahedral $3$-cycle**: `NicholsAlgebra.alt4ThreeCycle`,
  `NicholsAlgebra.alt4ThreeCycle_ne_one`, `NicholsAlgebra.orderOf_alt4ThreeCycle`,
  `NicholsAlgebra.isPUnipotentElem_alt4ThreeCycle`, `NicholsAlgebra.not_isReal_alt4ThreeCycle`,
  `NicholsAlgebra.inv_alt4ThreeCycle_notMem_conjClass`,
  `NicholsAlgebra.card_conjClass_alt4ThreeCycle`,
  `NicholsAlgebra.encard_conjClass_alt4ThreeCycle`.
- **Central-kernel $\mathrm{SL}_2$ structure**:
  `NicholsAlgebra.isPRegularElem_of_mem_center_sl2`,
  `NicholsAlgebra.map_ne_one_of_ker_le_center_sl2`,
  `NicholsAlgebra.ker_eq_bot_or_center_of_le_center_sl2`,
  `NicholsAlgebra.exists_mulEquiv_sl2_or_psl2_of_ker_le_center`.
- **Element orders & witnesses**: `NicholsAlgebra.not_even_orderOf_ge_four_psl2_of_card_five`,
  `NicholsAlgebra.not_even_orderOf_ge_four_psl2_five`,
  `NicholsAlgebra.orderOf_eq_four_of_even_ge_four_psl2_of_card_seven`,
  `NicholsAlgebra.orderOf_eq_four_of_even_ge_four_psl2_seven`,
  `NicholsAlgebra.exists_real_orderOf_three_alternating_five`,
  `NicholsAlgebra.exists_real_orderOf_five_alternating_five`,
  `NicholsAlgebra.exists_real_orderOf_five_psl2_five`,
  `NicholsAlgebra.exists_real_orderOf_three_psl2_seven`.
-/

@[expose] public section

namespace NicholsAlgebra

/-! ### Rank-One Lie Collapse Field Parameters -/

section LieTwoFieldParams

/-- Field-size parameter predicate $q = p^m \notin \{2, 3\}$ ($p$ prime, $m \ge 1$) for unipotent
Nichols algebra collapse in $\mathrm{SL}_2(\mathbb{F}_q)$ and $\mathrm{PSL}_2(\mathbb{F}_q)$. -/
def IsLieTwoCollapseFieldParam (p m : ℕ) : Prop :=
  p.Prime ∧ 1 ≤ m ∧ p ^ m ≠ 2 ∧ p ^ m ≠ 3

lemma isLieTwoCollapseFieldParam_def (p m : ℕ) :
    IsLieTwoCollapseFieldParam p m = (p.Prime ∧ 1 ≤ m ∧ p ^ m ≠ 2 ∧ p ^ m ≠ 3) :=
  rfl

@[simp, grind =]
lemma isLieTwoCollapseFieldParam_iff (p m : ℕ) :
    IsLieTwoCollapseFieldParam p m ↔ p.Prime ∧ 1 ≤ m ∧ p ^ m ≠ 2 ∧ p ^ m ≠ 3 :=
  Iff.rfl

/-- Every valid rank-one Lie collapse parameter pair `(p, m)` satisfies `4 ≤ p ^ m`. -/
theorem IsLieTwoCollapseFieldParam.four_le {p m : ℕ} (h : IsLieTwoCollapseFieldParam p m) :
    4 ≤ p ^ m := by
  obtain ⟨hp, hm, h2, h3⟩ := h
  have hp2 : 2 ≤ p := hp.two_le
  have hpow2 : 2 ≤ p ^ m := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm
  omega

/-- Characterization of `IsLieTwoCollapseFieldParam p m` via the prime-power lower bound
`4 ≤ p ^ m`. -/
theorem isLieTwoCollapseFieldParam_iff_four_le {p m : ℕ} :
    IsLieTwoCollapseFieldParam p m ↔ p.Prime ∧ 1 ≤ m ∧ 4 ≤ p ^ m :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.four_le⟩, fun ⟨hp, hm, h4⟩ ↦ ⟨hp, hm, by omega, by omega⟩⟩

/-- Positive witness for `IsLieTwoCollapseFieldParam`: $(p, m) = (2, 2)$ ($q = 4$). -/
theorem isLieTwoCollapseFieldParam_two_two : IsLieTwoCollapseFieldParam 2 2 := by
  rw [isLieTwoCollapseFieldParam_iff]; decide

/-- Positive witness for `IsLieTwoCollapseFieldParam`: $(p, m) = (5, 1)$ ($q = 5$). -/
theorem isLieTwoCollapseFieldParam_five_one : IsLieTwoCollapseFieldParam 5 1 := by
  rw [isLieTwoCollapseFieldParam_iff]; decide

/-- Positive witness for `IsLieTwoCollapseFieldParam`: $(p, m) = (7, 1)$ ($q = 7$). -/
theorem isLieTwoCollapseFieldParam_seven_one : IsLieTwoCollapseFieldParam 7 1 := by
  rw [isLieTwoCollapseFieldParam_iff]; decide

/-- Negative witness for `IsLieTwoCollapseFieldParam`: $(p, m) = (2, 1)$ ($q = 2$). -/
theorem not_isLieTwoCollapseFieldParam_two_one : ¬ IsLieTwoCollapseFieldParam 2 1 := by
  rw [isLieTwoCollapseFieldParam_iff]; decide

/-- Negative witness for `IsLieTwoCollapseFieldParam`: $(p, m) = (3, 1)$ ($q = 3$). -/
theorem not_isLieTwoCollapseFieldParam_three_one : ¬ IsLieTwoCollapseFieldParam 3 1 := by
  rw [isLieTwoCollapseFieldParam_iff]; decide

/-- For every valid rank-one Lie collapse parameter pair `(p, m)` ($p^m \ge 4$), the projective
special linear group $\mathrm{PSL}_2(\mathbb{F}_{p^m})$ is simple. -/
theorem isSimpleGroup_psl2_of_isLieTwoCollapseFieldParam {p m : ℕ} [Fact p.Prime]
    (h : IsLieTwoCollapseFieldParam p m) :
    IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m)) := by
  have hm : 1 ≤ m := h.2.1
  exact Matrix.ProjectiveSpecialLinearGroup.isSimpleGroup_of_four_le_natCard
    (by rw [GaloisField.card p m (by omega)]; exact h.four_le)

private def sl2Mat {R : Type*} [CommRing R] (a b c d : R) (hdet : a * d - b * c = 1) :
    Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d,
   by simpa only [Matrix.det_fin_two, Matrix.of_apply] using hdet⟩

/-- Over any commutative integral domain `R`, the projective special linear group
$\mathrm{PSL}_2(R)$ is not commutative. -/
theorem not_isMulCommutative_psl2 (R : Type*) [CommRing R] [IsDomain R] :
    ¬ IsMulCommutative (Matrix.ProjectiveSpecialLinearGroup (Fin 2) R) := by
  intro hc
  let u : Matrix.SpecialLinearGroup (Fin 2) R := sl2Mat 1 1 0 1 (by ring)
  let v : Matrix.SpecialLinearGroup (Fin 2) R := sl2Mat 1 0 1 1 (by ring)
  have hcomm : (QuotientGroup.mk u : Matrix.ProjectiveSpecialLinearGroup (Fin 2) R) *
      QuotientGroup.mk v = QuotientGroup.mk v * QuotientGroup.mk u :=
    hc.is_comm.comm _ _
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq_iff_div_mem,
    Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at hcomm
  rcases hcomm with h1 | hneg
  · have heq : u * v = v * u := div_eq_one.mp h1
    have h00 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) R ↦
      (M : Matrix (Fin 2) (Fin 2) R) 0 0) heq
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at h00
    simp only [u, v, sl2Mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, mul_one,
      mul_zero, add_zero] at h00
    exact one_ne_zero (α := R) (by linear_combination h00)
  · have heq : u * v = -(v * u) := by
      rw [div_eq_iff_eq_mul] at hneg
      simpa only [neg_one_mul] using hneg
    have h00 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) R ↦
      (M : Matrix (Fin 2) (Fin 2) R) 0 0) heq
    have h01 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) R ↦
      (M : Matrix (Fin 2) (Fin 2) R) 0 1) heq
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_mul] at h00 h01
    simp only [u, v, sl2Mat, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      mul_one, mul_zero, add_zero, zero_add] at h00 h01
    exact one_ne_zero (α := R) (by linear_combination h00 - h01)

end LieTwoFieldParams

/-! ### Tetrahedral $3$-Cycle in $\mathfrak{A}_4$ -/

section TetrahedralAlt4

/-- Canonical $3$-cycle $(0\;1\;2)$ in the alternating group $\mathfrak{A}_4$, representing one of
the two $4$-element tetrahedral $3$-unipotent conjugacy classes of
$\mathrm{PSL}_2(\mathbb{F}_3) \simeq \mathfrak{A}_4$. -/
def alt4ThreeCycle : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

lemma alt4ThreeCycle_def :
    alt4ThreeCycle =
      ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩ :=
  rfl

@[simp, grind =]
lemma alt4ThreeCycle_coe :
    (alt4ThreeCycle : Equiv.Perm (Fin 4)) = Equiv.swap 0 1 * Equiv.swap 1 2 :=
  rfl

/-- `alt4ThreeCycle` is non-identity in $\mathfrak{A}_4$. -/
theorem alt4ThreeCycle_ne_one : alt4ThreeCycle ≠ 1 := by
  decide

/-- `alt4ThreeCycle` has order $3$ in $\mathfrak{A}_4$. -/
theorem orderOf_alt4ThreeCycle : orderOf alt4ThreeCycle = 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact orderOf_eq_prime (by decide) alt4ThreeCycle_ne_one

/-- `alt4ThreeCycle` is $3$-unipotent in $\mathfrak{A}_4$. -/
theorem isPUnipotentElem_alt4ThreeCycle : IsPUnipotentElem 3 alt4ThreeCycle :=
  ⟨orderOf_pos_iff.mp (by rw [orderOf_alt4ThreeCycle]; decide), 1, by
    rw [orderOf_alt4ThreeCycle, pow_one]⟩

/-- The tetrahedral $3$-cycle `alt4ThreeCycle` is not conjugate to its inverse in
$\mathfrak{A}_4$. -/
theorem not_isReal_alt4ThreeCycle :
    ¬ ∃ t : alternatingGroup (Fin 4), conjAct t alt4ThreeCycle = alt4ThreeCycle⁻¹ := by
  rintro ⟨t, ht⟩
  revert t
  decide

/-- The inverse of `alt4ThreeCycle` does not lie in its conjugacy class in $\mathfrak{A}_4$. -/
theorem inv_alt4ThreeCycle_notMem_conjClass :
    alt4ThreeCycle⁻¹ ∉ conjClass (alternatingGroup (Fin 4)) alt4ThreeCycle :=
  not_isReal_alt4ThreeCycle

private lemma conjClass_alt4ThreeCycle_eq :
    conjClass (alternatingGroup (Fin 4)) alt4ThreeCycle =
      {alt4ThreeCycle,
       ⟨Equiv.swap 0 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
       ⟨Equiv.swap 0 3 * Equiv.swap 3 1, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
       ⟨Equiv.swap 1 3 * Equiv.swap 3 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩} := by
  ext τ
  simp only [mem_conjClass_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert τ
  decide

/-- The conjugacy class of `alt4ThreeCycle` in $\mathfrak{A}_4$ has extended cardinality $4$. -/
theorem encard_conjClass_alt4ThreeCycle :
    (conjClass (alternatingGroup (Fin 4)) alt4ThreeCycle).encard = 4 := by
  rw [conjClass_alt4ThreeCycle_eq,
    Set.encard_insert_of_notMem (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide),
    Set.encard_insert_of_notMem (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide),
    Set.encard_insert_of_notMem (by simp only [Set.mem_singleton_iff]; decide),
    Set.encard_singleton]
  rfl

/-- The conjugacy class of `alt4ThreeCycle` in $\mathfrak{A}_4$ has cardinality $4$. -/
theorem card_conjClass_alt4ThreeCycle :
    (conjClass (alternatingGroup (Fin 4)) alt4ThreeCycle).ncard = 4 := by
  rw [Set.ncard_def, encard_conjClass_alt4ThreeCycle]
  rfl

end TetrahedralAlt4

/-! ### Central-Kernel $\mathrm{SL}_2$ Structural Lemmas -/

section CentralKernelSL2

/-- Over any commutative ring `R` without zero divisors of prime characteristic `p`, every central
element of $\mathrm{SL}_2(R)$ is $p$-regular. -/
theorem isPRegularElem_of_mem_center_sl2 {R : Type*} [CommRing R] [NoZeroDivisors R]
    {p : ℕ} [Fact p.Prime] [CharP R p]
    {z : Matrix.SpecialLinearGroup (Fin 2) R}
    (hz : z ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) R)) :
    MonoidAlgebra.IsPRegularElem p z := by
  have hp : p.Prime := Fact.out
  rw [MonoidAlgebra.isPRegularElem_of_prime_iff hp]
  rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hz with rfl | rfl
  · exact ⟨IsOfFinOrder.one, by rw [orderOf_one]; exact hp.not_dvd_one⟩
  · by_cases hp2 : p = 2
    · subst hp2
      have hneg1 : (-1 : Matrix.SpecialLinearGroup (Fin 2) R) = 1 := by
        ext i j
        have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
        have hneg : (-1 : R) = 1 := by linear_combination -h2
        fin_cases i <;> fin_cases j <;> simp [hneg]
      rw [hneg1]
      exact ⟨IsOfFinOrder.one, by rw [orderOf_one]; exact hp.not_dvd_one⟩
    · have hsq : (-1 : Matrix.SpecialLinearGroup (Fin 2) R) ^ 2 = 1 := by simp
      refine ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hsq⟩, fun hdvd ↦ ?_⟩
      have hp_dvd2 : p ∣ 2 := hdvd.trans (orderOf_dvd_of_pow_eq_one hsq)
      have hpeq : p = 2 := le_antisymm (Nat.le_of_dvd (by decide) hp_dvd2) hp.two_le
      exact hp2 hpeq

/-- Any homomorphism $\varphi : \mathrm{SL}_2(R) \to^* G$ with central kernel over a commutative
ring `R` without zero divisors of prime characteristic `p` maps every nontrivial $p$-unipotent
element to a non-identity element. -/
theorem map_ne_one_of_ker_le_center_sl2 {R G : Type*} [CommRing R] [NoZeroDivisors R] [Group G]
    {p : ℕ} [Fact p.Prime] [CharP R p]
    (φ : Matrix.SpecialLinearGroup (Fin 2) R →* G)
    (hker : φ.ker ≤ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) R))
    {u : Matrix.SpecialLinearGroup (Fin 2) R} (hu : IsPUnipotentElem p u) (hu1 : u ≠ 1) :
    φ u ≠ 1 := fun h1 ↦
  hu1 (eq_one_of_isPUnipotentElem_of_isPRegularElem hu
    (isPRegularElem_of_mem_center_sl2 (hker (MonoidHom.mem_ker.mpr h1))))

/-- Every central-kernel homomorphism $\varphi : \mathrm{SL}_2(R) \to^* G$ over a commutative ring
without zero divisors has kernel equal to either $\bot$ or $Z(\mathrm{SL}_2(R))$. -/
theorem ker_eq_bot_or_center_of_le_center_sl2 {R G : Type*} [CommRing R] [NoZeroDivisors R]
    [Group G] (φ : Matrix.SpecialLinearGroup (Fin 2) R →* G)
    (hker : φ.ker ≤ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) R)) :
    φ.ker = ⊥ ∨ φ.ker = Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) R) := by
  by_cases hneg : (-1 : Matrix.SpecialLinearGroup (Fin 2) R) ∈ φ.ker
  · right
    refine le_antisymm hker fun z hz ↦ ?_
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hz with rfl | rfl
    · exact Subgroup.one_mem _
    · exact hneg
  · left
    refine (Subgroup.eq_bot_iff_forall _).mpr fun z hz ↦ ?_
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp (hker hz) with
      rfl | rfl
    · rfl
    · exact absurd hz hneg

/-- Every central-kernel homomorphism $\varphi : \mathrm{SL}_2(R) \to^* G$ over a commutative ring
without zero divisors identifies $\mathrm{im}(\varphi)$ compatibly with either $\mathrm{SL}_2(R)$
or $\mathrm{PSL}_2(R)$. -/
theorem exists_mulEquiv_sl2_or_psl2_of_ker_le_center {R G : Type*} [CommRing R] [NoZeroDivisors R]
    [Group G] (φ : Matrix.SpecialLinearGroup (Fin 2) R →* G)
    (hker : φ.ker ≤ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) R)) :
    (∃ e : Matrix.SpecialLinearGroup (Fin 2) R ≃* φ.range, ∀ g, (e g : G) = φ g) ∨
      (∃ e : Matrix.ProjectiveSpecialLinearGroup (Fin 2) R ≃* φ.range,
        ∀ g, (e (QuotientGroup.mk g) : G) = φ g) := by
  rcases ker_eq_bot_or_center_of_le_center_sl2 φ hker with hbot | hZ
  · left
    exact ⟨MulEquiv.ofBijective φ.rangeRestrict
      ⟨fun _ _ h ↦ (MonoidHom.ker_eq_bot_iff φ).mp hbot (congrArg Subtype.val h),
        φ.rangeRestrict_surjective⟩,
      fun _ ↦ rfl⟩
  · right
    let e₁ : Matrix.ProjectiveSpecialLinearGroup (Fin 2) R ≃*
        (Matrix.SpecialLinearGroup (Fin 2) R ⧸ φ.ker) :=
      QuotientGroup.congr (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) R)) φ.ker
        (MulEquiv.refl _) (by rw [hZ]; exact Subgroup.map_id _)
    let e₂ : (Matrix.SpecialLinearGroup (Fin 2) R ⧸ φ.ker) ≃* φ.range :=
      QuotientGroup.quotientKerEquivRange φ
    exact ⟨e₁.trans e₂, fun _ ↦ rfl⟩

end CentralKernelSL2

/-! ### Cayley–Hamilton Element-Order Arithmetic and Real Odd-Order Witnesses -/

section PSL2AndAlternatingArithmetic

private lemma cayley_hamilton_sl2 {R : Type*} [CommRing R]
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    g.1 ^ 2 = (g.1 0 0 + g.1 1 1) • g.1 - 1 := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 :=
    Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one g
  ext i j
  fin_cases i <;> fin_cases j
  · simp [sq, Matrix.mul_apply, Fin.sum_univ_two]; linear_combination -hdet
  · simp [sq, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [sq, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [sq, Matrix.mul_apply, Fin.sum_univ_two]; linear_combination -hdet

private lemma sl2_mul_lin_comb {R : Type*} [CommRing R]
    (g : Matrix.SpecialLinearGroup (Fin 2) R) (a b : R) :
    (a • g.1 + b • (1 : Matrix (Fin 2) (Fin 2) R)) * g.1 =
      (a * (g.1 0 0 + g.1 1 1) + b) • g.1 + (-a) • 1 := by
  rw [add_mul, smul_mul_assoc, ← sq, cayley_hamilton_sl2 g, smul_sub, smul_smul, smul_mul_assoc,
    one_mul]
  ext i j
  simp
  ring

private lemma mk_pow_eq_one_of_coe_eq_scalar {R : Type*} [CommRing R]
    {g : Matrix.SpecialLinearGroup (Fin 2) R} {n : ℕ} {c : R}
    (hpow : (g ^ n).1 = c • (1 : Matrix (Fin 2) (Fin 2) R)) :
    (QuotientGroup.mk g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) R) ^ n = 1 := by
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff]
  have hsc : Matrix.scalar (Fin 2) c = (g ^ n).1 := by
    rw [hpow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
  have hdet : c ^ 2 = 1 := by
    have hd := (g ^ n).2
    rw [← hsc, Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at hd
    exact hd
  exact ⟨c, by simpa only [Fintype.card_fin] using hdet, hsc⟩

private lemma sl2_chebyshev_powers {R : Type*} [CommRing R]
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    let t := g.1 0 0 + g.1 1 1
    g.1 ^ 2 = t • g.1 + (-1 : R) • 1 ∧
    g.1 ^ 3 = (t ^ 2 - 1) • g.1 + (-t) • 1 ∧
    g.1 ^ 4 = (t ^ 3 - 2 * t) • g.1 + (1 - t ^ 2) • 1 ∧
    g.1 ^ 5 = (t ^ 4 - 3 * t ^ 2 + 1) • g.1 + (2 * t - t ^ 3) • 1 ∧
    g.1 ^ 7 = (t ^ 6 - 5 * t ^ 4 + 6 * t ^ 2 - 1) • g.1 + (-t ^ 5 + 4 * t ^ 3 - 3 * t) • 1 := by
  intro t
  have h2 : g.1 ^ 2 = t • g.1 + (-1 : R) • 1 := by
    rw [cayley_hamilton_sl2 g]; ext i j; simp [t, sub_eq_add_neg]
  have h3 : g.1 ^ 3 = (t ^ 2 - 1) • g.1 + (-t) • 1 := by
    rw [pow_succ, h2, sl2_mul_lin_comb]; ext i j; simp [t]; ring
  have h4 : g.1 ^ 4 = (t ^ 3 - 2 * t) • g.1 + (1 - t ^ 2) • 1 := by
    rw [pow_succ, h3, sl2_mul_lin_comb]; ext i j; simp [t]; ring
  have h5 : g.1 ^ 5 = (t ^ 4 - 3 * t ^ 2 + 1) • g.1 + (2 * t - t ^ 3) • 1 := by
    rw [pow_succ, h4, sl2_mul_lin_comb]; ext i j; simp [t]; ring
  have h6 : g.1 ^ 6 = (t ^ 5 - 4 * t ^ 3 + 3 * t) • g.1 + (-(t ^ 4 - 3 * t ^ 2 + 1)) • 1 := by
    rw [pow_succ, h5, sl2_mul_lin_comb]; ext i j; simp [t]; ring
  have h7 : g.1 ^ 7 = (t ^ 6 - 5 * t ^ 4 + 6 * t ^ 2 - 1) • g.1 +
      (-t ^ 5 + 4 * t ^ 3 - 3 * t) • 1 := by
    rw [pow_succ, h6, sl2_mul_lin_comb]; ext i j; simp [t]; ring
  exact ⟨h2, h3, h4, h5, h7⟩

private lemma not_trace_mul_sq_sub_one_eq_zero_of_even_ge_four {F : Type*} [Field F]
    {g : Matrix.SpecialLinearGroup (Fin 2) F}
    (heven : Even (orderOf (QuotientGroup.mk g :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)))
    (hge4 : 4 ≤ orderOf (QuotientGroup.mk g :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) :
    (g.1 0 0 + g.1 1 1) * ((g.1 0 0 + g.1 1 1) ^ 2 - 1) ≠ 0 := by
  obtain ⟨h2, h3, _, _, _⟩ := sl2_chebyshev_powers g
  intro h01
  rcases mul_eq_zero.mp h01 with ht0 | ht1
  · have hg2 : (g ^ 2).1 = (-1 : F) • 1 := by
      rw [Matrix.SpecialLinearGroup.coe_pow, h2, ht0, zero_smul, zero_add]
    have hle := Nat.le_of_dvd (by decide)
      (orderOf_dvd_of_pow_eq_one (mk_pow_eq_one_of_coe_eq_scalar hg2))
    omega
  · have ht2 : (g.1 0 0 + g.1 1 1) ^ 2 = 1 := sub_eq_zero.mp ht1
    have hg3 : (g ^ 3).1 = (-(g.1 0 0 + g.1 1 1)) • 1 := by
      rw [Matrix.SpecialLinearGroup.coe_pow, h3, ht2, sub_self, zero_smul, zero_add]
    have hdvd := orderOf_dvd_of_pow_eq_one (mk_pow_eq_one_of_coe_eq_scalar hg3)
    exact absurd ((even_iff_two_dvd.mp heven).trans hdvd) (by decide)

/-- Local primality fact instance for `5`, supporting `GaloisField 5 1`. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Local primality fact instance for `7`, supporting `GaloisField 7 1`. -/
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Over any $5$-element field `F`, no element of $\mathrm{PSL}_2(F)$ has even order at least
$4$. -/
theorem not_even_orderOf_ge_four_psl2_of_card_five {F : Type*} [Field F] (hcardF : Nat.card F = 5)
    (x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) :
    ¬ (Even (orderOf x) ∧ 4 ≤ orderOf x) := by
  rintro ⟨heven, hge4⟩
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype F := Fintype.ofFinite F
  have h5zero : (5 : F) = 0 := by
    have hnsm : Fintype.card F • (1 : F) = 0 := by simp
    rwa [nsmul_eq_mul, mul_one, Fintype.card_eq_nat_card, hcardF] at hnsm
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨_, _, _, h5, _⟩ := sl2_chebyshev_powers g
  set t : F := g.1 0 0 + g.1 1 1
  have hF5 : t ^ 5 = t := by
    have hp := FiniteField.pow_card t
    rwa [Fintype.card_eq_nat_card, hcardF] at hp
  have hfac : t * (t ^ 2 - 1) * (t ^ 2 + 1) = 0 := by linear_combination hF5
  rcases mul_eq_zero.mp hfac with ht01 | ht4
  · exact not_trace_mul_sq_sub_one_eq_zero_of_even_ge_four heven hge4 ht01
  · have hc5 : t ^ 4 - 3 * t ^ 2 + 1 = 0 := by linear_combination (t ^ 2 - 4) * ht4 + h5zero
    have hg5 : (g ^ 5).1 = (2 * t - t ^ 3) • 1 := by
      rw [Matrix.SpecialLinearGroup.coe_pow, h5, hc5, zero_smul, zero_add]
    have hdvd := orderOf_dvd_of_pow_eq_one (mk_pow_eq_one_of_coe_eq_scalar hg5)
    exact absurd ((even_iff_two_dvd.mp heven).trans hdvd) (by decide)

/-- No element of $\mathrm{PSL}_2(\mathbb{F}_5)$ has even order at least $4$. -/
theorem not_even_orderOf_ge_four_psl2_five
    (x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 5 1)) :
    ¬ (Even (orderOf x) ∧ 4 ≤ orderOf x) :=
  not_even_orderOf_ge_four_psl2_of_card_five (GaloisField.card 5 1 (by decide)) x

/-- Over any $7$-element field `F`, every element of $\mathrm{PSL}_2(F)$ of even order at least $4$
has order exactly $4$. -/
theorem orderOf_eq_four_of_even_ge_four_psl2_of_card_seven {F : Type*} [Field F]
    (hcardF : Nat.card F = 7) {x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F}
    (heven : Even (orderOf x)) (hge4 : 4 ≤ orderOf x) :
    orderOf x = 4 := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype F := Fintype.ofFinite F
  have h7zero : (7 : F) = 0 := by
    have hnsm : Fintype.card F • (1 : F) = 0 := by simp
    rwa [nsmul_eq_mul, mul_one, Fintype.card_eq_nat_card, hcardF] at hnsm
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨_, _, h4, _, h7⟩ := sl2_chebyshev_powers g
  set t : F := g.1 0 0 + g.1 1 1
  have hF7 : t ^ 7 = t := by
    have hp := FiniteField.pow_card t
    rwa [Fintype.card_eq_nat_card, hcardF] at hp
  have hfac : t * (t ^ 2 - 1) * (t ^ 2 - 2) * (t ^ 2 - 4) = 0 := by
    linear_combination hF7 - (t ^ 5 - 2 * t ^ 3 + t) * h7zero
  rcases mul_eq_zero.mp hfac with ht012 | ht4
  · rcases mul_eq_zero.mp ht012 with ht01 | ht2
    · exact (not_trace_mul_sq_sub_one_eq_zero_of_even_ge_four heven hge4 ht01).elim
    · have hc4 : t ^ 3 - 2 * t = 0 := by linear_combination t * ht2
      have hg4 : (g ^ 4).1 = (1 - t ^ 2) • 1 := by
        rw [Matrix.SpecialLinearGroup.coe_pow, h4, hc4, zero_smul, zero_add]
      have hle := Nat.le_of_dvd (by decide)
        (orderOf_dvd_of_pow_eq_one (mk_pow_eq_one_of_coe_eq_scalar hg4))
      omega
  · have hc7 : t ^ 6 - 5 * t ^ 4 + 6 * t ^ 2 - 1 = 0 := by
      linear_combination (t ^ 4 - t ^ 2 + 2) * ht4 + (1 : F) * h7zero
    have hg7 : (g ^ 7).1 = (-t ^ 5 + 4 * t ^ 3 - 3 * t) • 1 := by
      rw [Matrix.SpecialLinearGroup.coe_pow, h7, hc7, zero_smul, zero_add]
    have hdvd := orderOf_dvd_of_pow_eq_one (mk_pow_eq_one_of_coe_eq_scalar hg7)
    exact absurd ((even_iff_two_dvd.mp heven).trans hdvd) (by decide)

/-- Every element of $\mathrm{PSL}_2(\mathbb{F}_7)$ of even order at least $4$ has order exactly
$4$. -/
theorem orderOf_eq_four_of_even_ge_four_psl2_seven
    {x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 7 1)}
    (heven : Even (orderOf x)) (hge4 : 4 ≤ orderOf x) :
    orderOf x = 4 :=
  orderOf_eq_four_of_even_ge_four_psl2_of_card_seven (GaloisField.card 7 1 (by decide)) heven hge4

/-- The alternating group $\mathfrak{A}_5$ contains a real element of odd order $3$ (the $3$-cycle
$(0\;1\;2)$ inverted by $(0\;1)(3\;4)$). -/
theorem exists_real_orderOf_three_alternating_five :
    ∃ σ : alternatingGroup (Fin 5),
      σ ≠ 1 ∧ Odd (orderOf σ) ∧ ∃ t : alternatingGroup (Fin 5), conjAct t σ = σ⁻¹ := by
  let σ : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let t : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 3 4, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have hne : σ ≠ 1 := by decide
  have hord : orderOf σ = 3 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact orderOf_eq_prime (by decide) hne
  exact ⟨σ, hne, by rw [hord]; decide, t, by decide⟩

/-- The alternating group $\mathfrak{A}_5$ contains a real element of odd order $5$ (the $5$-cycle
$(0\;1\;2\;3\;4)$ inverted by $(1\;4)(2\;3)$). -/
theorem exists_real_orderOf_five_alternating_five :
    ∃ σ : alternatingGroup (Fin 5),
      σ ≠ 1 ∧ Odd (orderOf σ) ∧ ∃ t : alternatingGroup (Fin 5), conjAct t σ = σ⁻¹ := by
  let σ : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4,
      Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let t : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 1 4 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have hne : σ ≠ 1 := by decide
  have hord : orderOf σ = 5 := orderOf_eq_prime (by decide) hne
  exact ⟨σ, hne, by rw [hord]; decide, t, by decide⟩

private lemma mk_sl2Mat_ne_one_of_zero_one_ne_zero {R : Type*} [CommRing R] [NoZeroDivisors R]
    {a b c d : R} {hdet : a * d - b * c = 1} (hb : b ≠ 0) :
    (QuotientGroup.mk (sl2Mat a b c d hdet) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) R) ≠
      1 := by
  intro h1
  rw [QuotientGroup.eq_one_iff,
    Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at h1
  rcases h1 with heq | heq
  · have h01 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) R ↦ M.1 0 1) heq
    simp only [sl2Mat, Matrix.of_apply, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
    exact hb h01
  · have h01 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) R ↦ M.1 0 1) heq
    simp only [sl2Mat, Matrix.of_apply, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_one, Matrix.neg_apply,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), neg_zero] at h01
    exact hb h01

/-- The projective special linear group $\mathrm{PSL}_2(\mathbb{F}_5)$ contains a real element of
odd order $5$ (the unipotent transvection conjugated by $\mathrm{diag}(2, 3)$). -/
theorem exists_real_orderOf_five_psl2_five :
    ∃ x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 5 1),
      x ≠ 1 ∧ Odd (orderOf x) ∧
        ∃ t : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 5 1),
          conjAct t x = x⁻¹ := by
  let F := GaloisField 5 1
  have h5 : (5 : F) = 0 := CharP.cast_eq_zero F 5
  let g : Matrix.SpecialLinearGroup (Fin 2) F := sl2Mat 1 1 0 1 (by ring)
  let t : Matrix.SpecialLinearGroup (Fin 2) F := sl2Mat 2 0 0 3 (by linear_combination h5)
  let x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F := QuotientGroup.mk g
  have hx1 : x ≠ 1 := mk_sl2Mat_ne_one_of_zero_one_ne_zero one_ne_zero
  have hg5 : g ^ 5 = 1 := by
    ext i j
    have hpow : ∀ n : ℕ, (g ^ n).1 =
        Matrix.of fun r s : Fin 2 ↦
          match r, s with
          | 0, 0 => 1
          | 0, 1 => (n : F)
          | 1, 0 => 0
          | 1, 1 => 1 := by
      intro n
      induction n with
      | zero =>
        ext r s; fin_cases r <;> fin_cases s <;> simp
      | succ k ih =>
        rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
        ext r s
        fin_cases r <;> fin_cases s <;>
          simp [g, sl2Mat, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
    rw [hpow 5]
    fin_cases i <;> fin_cases j <;> simp [h5]
  have hx5 : x ^ 5 = 1 := by rw [← QuotientGroup.mk_pow, hg5, QuotientGroup.mk_one]
  have hord : orderOf x = 5 := orderOf_eq_prime hx5 hx1
  have hconj_sl : conjAct t g = g⁻¹ := by
    rw [conjAct_apply, mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, t, g, sl2Mat, Matrix.of_apply]
    · ring
    · linear_combination h5
    · ring
    · ring
  refine ⟨x, hx1, by rw [hord]; decide, QuotientGroup.mk t, ?_⟩
  rw [conjAct_apply, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    ← conjAct_apply, hconj_sl, QuotientGroup.mk_inv]

/-- The projective special linear group $\mathrm{PSL}_2(\mathbb{F}_7)$ contains a real element of
odd order $3$. -/
theorem exists_real_orderOf_three_psl2_seven :
    ∃ x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 7 1),
      x ≠ 1 ∧ Odd (orderOf x) ∧
        ∃ t : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 7 1),
          conjAct t x = x⁻¹ := by
  let F := GaloisField 7 1
  have h7 : (7 : F) = 0 := CharP.cast_eq_zero F 7
  let g : Matrix.SpecialLinearGroup (Fin 2) F := sl2Mat 1 1 (-1) 0 (by ring)
  let t : Matrix.SpecialLinearGroup (Fin 2) F := sl2Mat 3 4 1 (-3) (by linear_combination -2 * h7)
  let x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F := QuotientGroup.mk g
  have hx1 : x ≠ 1 := mk_sl2Mat_ne_one_of_zero_one_ne_zero one_ne_zero
  have hg3 : g ^ 3 = -1 := by
    ext i j
    rw [pow_succ, pow_two, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp [g, sl2Mat, Matrix.mul_apply, Fin.sum_univ_two]
  have hx3 : x ^ 3 = 1 := by
    rw [← QuotientGroup.mk_pow, hg3, QuotientGroup.eq_one_iff,
      Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
    exact Or.inr rfl
  have hord : orderOf x = 3 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact orderOf_eq_prime hx3 hx1
  have hconj_sl : conjAct t g = g⁻¹ := by
    rw [conjAct_apply, mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, t, g, sl2Mat, Matrix.of_apply] <;>
      ring
  refine ⟨x, hx1, by rw [hord]; decide, QuotientGroup.mk t, ?_⟩
  rw [conjAct_apply, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    ← conjAct_apply, hconj_sl, QuotientGroup.mk_inv]

end PSL2AndAlternatingArithmetic

end NicholsAlgebra
