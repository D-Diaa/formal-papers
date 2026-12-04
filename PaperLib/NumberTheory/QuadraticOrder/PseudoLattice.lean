module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Real Pseudo-Lattices, Real Multiplication, and Möbius Homothety Equivalence

Real pseudo-lattices $\Lambda_\theta = \mathbb{Z} + \mathbb{Z}\theta \subseteq \mathbb{R}$,
positive cones $\Lambda_\theta^+ = \Lambda_\theta \cap [0, \infty)$, endomorphism (multiplier)
subrings $\mathrm{End}(\Lambda_\theta) = \{\alpha \in \mathbb{R} \mid \alpha \Lambda_\theta
\subseteq \Lambda_\theta\}$, real multiplication in the sense of Manin (2004), and the
$\mathrm{GL}_2(\mathbb{Z})$ Möbius fractional linear action implementing Rieffel--Manin
homothety / Morita equivalence.

## Main declarations

- Real pseudo-lattices & positive cones: `pseudoLattice`, `pseudoLattice_def`,
  `mem_pseudoLattice_iff`, `one_mem_pseudoLattice`, `self_mem_pseudoLattice`,
  `intCast_mem_pseudoLattice`, `pseudoLattice_rat`, `eq_of_int_add_mul_eq`,
  `pseudoLatticeAddEquiv`, `pseudoLatticePos`, `pseudoLatticePos_def`,
  `mem_pseudoLatticePos_iff`, `mem_pseudoLatticePos_and_neg_iff`, `mem_pseudoLatticePos_or_neg`.
- Endomorphism ring & real multiplication: `pseudoLatticeEnd`, `pseudoLatticeEnd_def`,
  `mem_pseudoLatticeEnd_iff`, `intCast_mem_pseudoLatticeEnd`,
  `mem_pseudoLatticeEnd_iff_generators`, `pseudoLatticeEnd_eq_pseudoLattice_iff`,
  `HasRealMultiplication`, `hasRealMultiplication_def`, `hasRealMultiplication_iff`,
  `exists_monic_quadratic_of_mem_pseudoLatticeEnd`, `isIntegral_of_mem_pseudoLatticeEnd`,
  `hasRealMultiplication_iff_exists_quadratic`, `hasRealMultiplication_iff_exists_polynomial`,
  `pseudoLatticeEnd_sqrt`, `hasRealMultiplication_sqrt_iff`,
  `pseudoLatticeEnd_half_one_add_sqrt`, `hasRealMultiplication_half_one_add_sqrt`.
- $\mathrm{GL}_2(\mathbb{Z})$ Möbius action & homothety equivalence: `mobiusAction`,
  `mobiusDenom_ne_zero`, `irrational_mobiusAction`, `mobiusAction_one`, `mobiusAction_mul`,
  `exists_homothety_iff_exists_mobiusAction`, `exists_pos_homothety_iff_exists_mobiusAction`,
  `exists_pos_cone_homothety_of_mobiusAction`, `pseudoLatticeEnd_eq_of_homothety`,
  `pseudoLatticeEnd_mobiusAction`, `hasRealMultiplication_mobiusAction_iff`,
  `pseudoLatticeEnd_slAction`.
- Concrete examples: `hasRealMultiplication_sqrt_two`, `hasRealMultiplication_sqrt_fifteen`,
  `hasRealMultiplication_goldenRatio`, `pseudoLatticeEnd_rat`, `not_hasRealMultiplication_rat`,
  `not_hasRealMultiplication_zero`, `irrational_cbrt_two`, `not_hasRealMultiplication_cbrt_two`,
  `pseudoLatticeEnd_cbrt_two_eq_bot`.
-/

public section

namespace TauCeti.QuadraticOrder

/-! ### 1. Real Pseudo-Lattices and Positive Cones -/

/-- The real pseudo-lattice $\Lambda_\theta = \mathbb{Z} + \mathbb{Z}\theta$ in $\mathbb{R}$. -/
@[expose]
def pseudoLattice (θ : ℝ) : AddSubgroup ℝ :=
  AddSubgroup.zmultiples (1 : ℝ) ⊔ AddSubgroup.zmultiples θ

/-- Definitional unfolding of `pseudoLattice`. -/
theorem pseudoLattice_def (θ : ℝ) :
    pseudoLattice θ = AddSubgroup.zmultiples (1 : ℝ) ⊔ AddSubgroup.zmultiples θ := rfl

/-- Membership criterion for `pseudoLattice θ`: elements have the form $m + n\theta$. -/
theorem mem_pseudoLattice_iff {θ x : ℝ} :
    x ∈ pseudoLattice θ ↔ ∃ m n : ℤ, (m : ℝ) + n * θ = x := by
  rw [pseudoLattice_def, AddSubgroup.mem_sup]
  refine ⟨fun ⟨_, ha, _, hb, h⟩ ↦ ?_, fun ⟨m, n, h⟩ ↦
    ⟨m • (1 : ℝ), AddSubgroup.zsmul_mem_zmultiples 1 m,
      n • θ, AddSubgroup.zsmul_mem_zmultiples θ n, by simpa [zsmul_eq_mul] using h⟩⟩
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
  exact ⟨m, n, by simpa [zsmul_eq_mul] using h⟩

/-- Every integer linear combination $m + n\theta$ belongs to $\Lambda_\theta$. -/
theorem int_add_mul_mem_pseudoLattice (θ : ℝ) (m n : ℤ) : (m : ℝ) + n * θ ∈ pseudoLattice θ :=
  mem_pseudoLattice_iff.mpr ⟨m, n, rfl⟩

/-- Every integer belongs to the real pseudo-lattice $\Lambda_\theta$. -/
theorem intCast_mem_pseudoLattice (θ : ℝ) (m : ℤ) : (m : ℝ) ∈ pseudoLattice θ :=
  mem_pseudoLattice_iff.mpr ⟨m, 0, by simp⟩

/-- The unit $1$ belongs to $\Lambda_\theta$. -/
theorem one_mem_pseudoLattice (θ : ℝ) : (1 : ℝ) ∈ pseudoLattice θ :=
  mem_pseudoLattice_iff.mpr ⟨1, 0, by simp⟩

/-- The slope $\theta$ belongs to $\Lambda_\theta$. -/
theorem self_mem_pseudoLattice (θ : ℝ) : θ ∈ pseudoLattice θ :=
  mem_pseudoLattice_iff.mpr ⟨0, 1, by simp⟩

/-- For a rational slope $q \in \mathbb{Q}$ with reduced denominator $d$,
$\Lambda_q = d^{-1}\mathbb{Z}$. -/
theorem pseudoLattice_rat (q : ℚ) :
    pseudoLattice (q : ℝ) = AddSubgroup.zmultiples ((q.den : ℝ)⁻¹) := by
  have hd_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hq_cast : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  ext x; simp only [mem_pseudoLattice_iff, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
  refine ⟨fun ⟨m, n, h⟩ ↦ ⟨m * (q.den : ℤ) + n * q.num, by
    rw [← h, hq_cast]; push_cast; field_simp [hd_ne]⟩, fun ⟨k, h⟩ ↦ ?_⟩
  have hcop : Int.gcd q.num (q.den : ℤ) = 1 := by simpa [Int.gcd] using q.reduced
  have hbez : (1 : ℤ) = q.num * Int.gcdA q.num (q.den : ℤ) +
      (q.den : ℤ) * Int.gcdB q.num (q.den : ℤ) := by
    have hg := Int.gcd_eq_gcd_ab q.num (q.den : ℤ); rw [hcop] at hg; exact_mod_cast hg
  have hbezR : (1 : ℝ) = (q.num : ℝ) * (Int.gcdA q.num (q.den : ℤ) : ℝ) +
      (q.den : ℝ) * (Int.gcdB q.num (q.den : ℤ) : ℝ) := by exact_mod_cast hbez
  refine ⟨k * Int.gcdB q.num (q.den : ℤ), k * Int.gcdA q.num (q.den : ℤ), ?_⟩
  rw [← h, hq_cast]; push_cast; field_simp [hd_ne]; linear_combination (k : ℝ) * hbezR.symm

/-- For irrational $\theta$, $m + n\theta = 0$ ($m, n \in \mathbb{Z}$) implies $m = 0$ and
$n = 0$. -/
theorem eq_zero_of_int_add_mul_eq_zero {θ : ℝ} (hθ : Irrational θ) {m n : ℤ}
    (h : (m : ℝ) + n * θ = 0) : m = 0 ∧ n = 0 := by
  have hn : n = 0 := by
    by_contra hn0
    refine hθ ⟨(-m : ℚ) / (n : ℚ), ?_⟩
    push_cast; rw [div_eq_iff (Int.cast_ne_zero.mpr hn0)]; linarith
  subst hn; exact ⟨by simpa using h, rfl⟩

/-- Unique representation in $\Lambda_\theta$ for irrational $\theta$:
$m_1 + n_1 \theta = m_2 + n_2 \theta$ implies $m_1 = m_2$ and $n_1 = n_2$. -/
theorem eq_of_int_add_mul_eq {θ : ℝ} (hθ : Irrational θ) {m₁ n₁ m₂ n₂ : ℤ}
    (h : (m₁ : ℝ) + n₁ * θ = (m₂ : ℝ) + n₂ * θ) : m₁ = m₂ ∧ n₁ = n₂ := by
  obtain ⟨hm, hn⟩ := eq_zero_of_int_add_mul_eq_zero hθ
    (by push_cast; linarith : ((m₁ - m₂ : ℤ) : ℝ) + ((n₁ - n₂ : ℤ) : ℝ) * θ = 0)
  exact ⟨sub_eq_zero.mp hm, sub_eq_zero.mp hn⟩

/-- Canonical additive isomorphism $\mathbb{Z} \times \mathbb{Z} \simeq_+ \Lambda_\theta$
for an irrational slope $\theta$, sending $(m, n)$ to $m + n\theta$. -/
@[expose]
noncomputable def pseudoLatticeAddEquiv {θ : ℝ} (hθ : Irrational θ) :
    (ℤ × ℤ) ≃+ pseudoLattice θ :=
  AddEquiv.ofBijective
    ({ toFun := fun p ↦ ⟨(p.1 : ℝ) + p.2 * θ, int_add_mul_mem_pseudoLattice θ p.1 p.2⟩
       map_zero' := Subtype.ext (by simp)
       map_add' := fun p q ↦ Subtype.ext (by
         simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add]; push_cast; ring) } :
      (ℤ × ℤ) →+ pseudoLattice θ) <|
    ⟨fun p q hpq ↦ let ⟨h1, h2⟩ := eq_of_int_add_mul_eq hθ (congrArg Subtype.val hpq)
      Prod.ext h1 h2,
     fun ⟨_, hx⟩ ↦ let ⟨m, n, hm⟩ := mem_pseudoLattice_iff.mp hx
      ⟨(m, n), Subtype.ext hm⟩⟩

/-- Explicit value of `pseudoLatticeAddEquiv` on $(m, n)$. -/
theorem pseudoLatticeAddEquiv_apply {θ : ℝ} (hθ : Irrational θ) (m n : ℤ) :
    pseudoLatticeAddEquiv hθ (m, n) =
      ⟨(m : ℝ) + n * θ, int_add_mul_mem_pseudoLattice θ m n⟩ := rfl

/-- Underlying real value of `pseudoLatticeAddEquiv hθ p`. -/
@[simp]
theorem coe_pseudoLatticeAddEquiv_apply {θ : ℝ} (hθ : Irrational θ) (p : ℤ × ℤ) :
    (pseudoLatticeAddEquiv hθ p : ℝ) = (p.1 : ℝ) + p.2 * θ := rfl

/-- Left inverse action of `pseudoLatticeAddEquiv` on $m + n\theta$. -/
@[simp]
theorem pseudoLatticeAddEquiv_symm_mk {θ : ℝ} (hθ : Irrational θ) (m n : ℤ) :
    (pseudoLatticeAddEquiv hθ).symm
      ⟨(m : ℝ) + n * θ, int_add_mul_mem_pseudoLattice θ m n⟩ = (m, n) :=
  (pseudoLatticeAddEquiv hθ).symm_apply_apply (m, n)

/-- Every real pseudo-lattice $\Lambda_\theta$ is nontrivial (it contains $0$ and $1$). -/
instance instNontrivialPseudoLattice (θ : ℝ) : Nontrivial (pseudoLattice θ) :=
  ⟨⟨0, (pseudoLattice θ).zero_mem⟩, ⟨1, one_mem_pseudoLattice θ⟩,
    fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩

/-- The positive cone $\Lambda_\theta^+ = \{x \in \Lambda_\theta \mid 0 \le x\}$. -/
@[expose]
def pseudoLatticePos (θ : ℝ) : AddSubmonoid ℝ where
  carrier := {x : ℝ | x ∈ pseudoLattice θ ∧ 0 ≤ x}
  add_mem' := fun ⟨hx, hx0⟩ ⟨hy, hy0⟩ ↦ ⟨(pseudoLattice θ).add_mem hx hy, add_nonneg hx0 hy0⟩
  zero_mem' := ⟨(pseudoLattice θ).zero_mem, le_refl 0⟩

/-- Definitional unfolding of `pseudoLatticePos`. -/
theorem pseudoLatticePos_def (θ : ℝ) :
    (pseudoLatticePos θ : Set ℝ) = {x : ℝ | x ∈ pseudoLattice θ ∧ 0 ≤ x} := rfl

/-- Membership criterion for the positive cone `pseudoLatticePos θ`. -/
@[simp, grind =]
theorem mem_pseudoLatticePos_iff {θ x : ℝ} :
    x ∈ pseudoLatticePos θ ↔ x ∈ pseudoLattice θ ∧ 0 ≤ x := Iff.rfl

/-- Pointedness: $x \in \Lambda_\theta^+$ and $-x \in \Lambda_\theta^+$ iff $x = 0$. -/
theorem mem_pseudoLatticePos_and_neg_iff {θ x : ℝ} :
    x ∈ pseudoLatticePos θ ∧ -x ∈ pseudoLatticePos θ ↔ x = 0 :=
  ⟨fun ⟨⟨_, hx⟩, ⟨_, hnx⟩⟩ ↦ by linarith, fun h ↦ by subst h; simp⟩

/-- Totality: every $x \in \Lambda_\theta$ lies in $\Lambda_\theta^+$ or $-\Lambda_\theta^+$. -/
theorem mem_pseudoLatticePos_or_neg {θ x : ℝ} (hx : x ∈ pseudoLattice θ) :
    x ∈ pseudoLatticePos θ ∨ -x ∈ pseudoLatticePos θ :=
  (le_total 0 x).elim (fun h ↦ Or.inl ⟨hx, h⟩)
    (fun h ↦ Or.inr ⟨(pseudoLattice θ).neg_mem hx, neg_nonneg.mpr h⟩)

/-- A strictly positive homothety sending $\Lambda_{\theta'}$ onto $\Lambda_\theta$ preserves
positive cones. -/
theorem mem_pseudoLatticePos_iff_of_homothety_pos {θ θ' c : ℝ} (hc : 0 < c)
    (h : ∀ x : ℝ, x ∈ pseudoLattice θ' ↔ c * x ∈ pseudoLattice θ) (x : ℝ) :
    x ∈ pseudoLatticePos θ' ↔ c * x ∈ pseudoLatticePos θ := by
  simp only [mem_pseudoLatticePos_iff, h x, mul_nonneg_iff_of_pos_left hc]

/-! ### 2. Endomorphism Ring and Real Multiplication -/

/-- The endomorphism (multiplier) subring
$\mathrm{End}(\Lambda_\theta) = \{\alpha \in \mathbb{R} \mid \alpha \Lambda_\theta \subseteq
\Lambda_\theta\}$. -/
@[expose]
def pseudoLatticeEnd (θ : ℝ) : Subring ℝ where
  carrier := {α : ℝ | ∀ x ∈ pseudoLattice θ, α * x ∈ pseudoLattice θ}
  mul_mem' hα hβ x hx := by rw [mul_assoc]; exact hα _ (hβ x hx)
  one_mem' x hx := by simpa using hx
  add_mem' hα hβ x hx := by rw [add_mul]; exact (pseudoLattice θ).add_mem (hα x hx) (hβ x hx)
  zero_mem' x _ := by rw [zero_mul]; exact (pseudoLattice θ).zero_mem
  neg_mem' hα x hx := by rw [neg_mul]; exact (pseudoLattice θ).neg_mem (hα x hx)

/-- Definitional unfolding of `pseudoLatticeEnd`. -/
theorem pseudoLatticeEnd_def (θ : ℝ) :
    (pseudoLatticeEnd θ : Set ℝ) =
      {α : ℝ | ∀ x ∈ pseudoLattice θ, α * x ∈ pseudoLattice θ} := rfl

/-- Membership criterion for the endomorphism ring `pseudoLatticeEnd θ`. -/
theorem mem_pseudoLatticeEnd_iff {θ α : ℝ} :
    α ∈ pseudoLatticeEnd θ ↔ ∀ x ∈ pseudoLattice θ, α * x ∈ pseudoLattice θ := Iff.rfl

/-- Every integer multiplies $\Lambda_\theta$ into itself. -/
theorem intCast_mem_pseudoLatticeEnd (θ : ℝ) (n : ℤ) : (n : ℝ) ∈ pseudoLatticeEnd θ :=
  fun x hx ↦ by simpa [zsmul_eq_mul] using (pseudoLattice θ).zsmul_mem hx n

/-- Every endomorphism of $\Lambda_\theta$ lies in $\Lambda_\theta$ itself. -/
theorem mem_pseudoLattice_of_mem_pseudoLatticeEnd {θ α : ℝ} (hα : α ∈ pseudoLatticeEnd θ) :
    α ∈ pseudoLattice θ := by simpa using hα 1 (one_mem_pseudoLattice θ)

/-- Generator criterion: $\alpha \in \mathrm{End}(\Lambda_\theta)$ iff $\alpha \in \Lambda_\theta$
and $\alpha \theta \in \Lambda_\theta$. -/
theorem mem_pseudoLatticeEnd_iff_generators {θ α : ℝ} :
    α ∈ pseudoLatticeEnd θ ↔ α ∈ pseudoLattice θ ∧ α * θ ∈ pseudoLattice θ := by
  refine ⟨fun hα ↦ ⟨mem_pseudoLattice_of_mem_pseudoLatticeEnd hα,
      hα θ (self_mem_pseudoLattice θ)⟩, fun ⟨h1, hθ⟩ x hx ↦ ?_⟩
  obtain ⟨m, n, rfl⟩ := mem_pseudoLattice_iff.mp hx
  rw [show α * ((m : ℝ) + n * θ) = m • α + n • (α * θ) by simp only [zsmul_eq_mul]; ring]
  exact (pseudoLattice θ).add_mem ((pseudoLattice θ).zsmul_mem h1 m)
    ((pseudoLattice θ).zsmul_mem hθ n)

/-- $\mathrm{End}(\Lambda_\theta) = \Lambda_\theta$ as sets iff
$\theta \in \mathrm{End}(\Lambda_\theta)$. -/
theorem pseudoLatticeEnd_eq_pseudoLattice_iff (θ : ℝ) :
    (pseudoLatticeEnd θ : Set ℝ) = (pseudoLattice θ : Set ℝ) ↔ θ ∈ pseudoLatticeEnd θ := by
  refine ⟨fun h ↦ ?_, fun hθ ↦ Set.Subset.antisymm
      (fun _ hα ↦ mem_pseudoLattice_of_mem_pseudoLatticeEnd hα) fun α hα ↦ ?_⟩
  · change θ ∈ (pseudoLatticeEnd θ : Set ℝ); rw [h]; exact self_mem_pseudoLattice θ
  · obtain ⟨m, n, rfl⟩ := mem_pseudoLattice_iff.mp hα
    exact (pseudoLatticeEnd θ).add_mem (intCast_mem_pseudoLatticeEnd θ m)
      ((pseudoLatticeEnd θ).mul_mem (intCast_mem_pseudoLatticeEnd θ n) hθ)

/-- If $\theta^2 = c + t\theta$ ($c, t \in \mathbb{Z}$), then
$\mathrm{End}(\Lambda_\theta) = \Lambda_\theta$ as sets. -/
theorem pseudoLatticeEnd_eq_pseudoLattice_of_monic_quadratic {θ : ℝ} {c t : ℤ}
    (h : θ ^ 2 = (c : ℝ) + t * θ) :
    (pseudoLatticeEnd θ : Set ℝ) = (pseudoLattice θ : Set ℝ) :=
  (pseudoLatticeEnd_eq_pseudoLattice_iff θ).mpr <| mem_pseudoLatticeEnd_iff_generators.mpr
    ⟨self_mem_pseudoLattice θ, mem_pseudoLattice_iff.mpr ⟨c, t, by rw [← sq, h]⟩⟩

/-- A real number $\theta$ admits *real multiplication* if $\mathrm{End}(\Lambda_\theta)$
strictly contains $\mathbb{Z}$. -/
@[expose]
def HasRealMultiplication (θ : ℝ) : Prop :=
  ∃ α ∈ pseudoLatticeEnd θ, ¬ ∃ n : ℤ, (n : ℝ) = α

/-- Definitional unfolding of `HasRealMultiplication`. -/
theorem hasRealMultiplication_def (θ : ℝ) :
    HasRealMultiplication θ ↔ ∃ α ∈ pseudoLatticeEnd θ, ¬ ∃ n : ℤ, (n : ℝ) = α := Iff.rfl

/-- Equivalent characterization of `HasRealMultiplication` avoiding nested negation. -/
theorem hasRealMultiplication_iff {θ : ℝ} :
    HasRealMultiplication θ ↔ ∃ α ∈ pseudoLatticeEnd θ, ∀ n : ℤ, (n : ℝ) ≠ α := by
  simp only [hasRealMultiplication_def, not_exists]

/-- $\theta$ admits real multiplication iff $\mathrm{End}(\Lambda_\theta) \neq \bot$
in the lattice of subrings of $\mathbb{R}$. -/
theorem hasRealMultiplication_iff_end_ne_bot (θ : ℝ) :
    HasRealMultiplication θ ↔ pseudoLatticeEnd θ ≠ ⊥ := by
  rw [hasRealMultiplication_iff]
  refine ⟨fun ⟨α, hα, hnot⟩ hbot ↦ let ⟨n, hn⟩ := Subring.mem_bot.mp (hbot ▸ hα); hnot n hn,
    fun hne ↦ ?_⟩
  have hnotle : ¬ pseudoLatticeEnd θ ≤ ⊥ := fun hle ↦ hne (le_antisymm hle bot_le)
  obtain ⟨α, hα, hαbot⟩ := IsConcreteLE.not_le_iff_exists.mp hnotle
  exact ⟨α, hα, fun n hn ↦ hαbot (Subring.mem_bot.mpr ⟨n, hn⟩)⟩

/-- **Quadratic Integrality Theorem**: every $\alpha \in \mathrm{End}(\Lambda_\theta)$ satisfies
a monic quadratic equation $\alpha^2 - t\alpha + n = 0$ with $t, n \in \mathbb{Z}$. -/
theorem exists_monic_quadratic_of_mem_pseudoLatticeEnd {θ α : ℝ}
    (hα : α ∈ pseudoLatticeEnd θ) : ∃ t n : ℤ, α ^ 2 - (t : ℝ) * α + n = 0 := by
  obtain ⟨h1, h2⟩ := mem_pseudoLatticeEnd_iff_generators.mp hα
  obtain ⟨m, k, hm⟩ := mem_pseudoLattice_iff.mp h1
  obtain ⟨p, q, hp⟩ := mem_pseudoLattice_iff.mp h2
  refine ⟨m + q, m * q - k * p, ?_⟩
  push_cast; linear_combination ((q : ℝ) - α) * hm - (k : ℝ) * hp

/-- Every endomorphism $\alpha \in \mathrm{End}(\Lambda_\theta)$ is integral over $\mathbb{Z}$. -/
theorem isIntegral_of_mem_pseudoLatticeEnd {θ α : ℝ} (hα : α ∈ pseudoLatticeEnd θ) :
    IsIntegral ℤ α := by
  obtain ⟨t, n, htn⟩ := exists_monic_quadratic_of_mem_pseudoLatticeEnd hα
  refine ⟨Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C n, ?_, ?_⟩
  · have h1 : (Polynomial.C t * Polynomial.X : Polynomial ℤ).degree ≤ 1 :=
      (Polynomial.degree_mul_le _ _).trans <|
        (add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X])).trans le_rfl
    have hdeg : (Polynomial.C t * Polynomial.X - Polynomial.C n : Polynomial ℤ).degree <
        (Polynomial.X ^ 2 : Polynomial ℤ).degree :=
      lt_of_le_of_lt ((Polynomial.degree_sub_le _ _).trans
        (max_le h1 (Polynomial.degree_C_le.trans (by decide)))) (by simp)
    convert (Polynomial.monic_X_pow (R := ℤ) 2).sub_of_left hdeg using 1; ring
  · rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X]
    simpa using htn

/-- If $\theta$ admits real multiplication, then $a\theta^2 + b\theta + c = 0$ for some
$a, b, c \in \mathbb{Z}$ with $a \neq 0$. -/
theorem exists_quadratic_of_hasRealMultiplication {θ : ℝ} (h : HasRealMultiplication θ) :
    ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * θ ^ 2 + b * θ + c = 0 := by
  obtain ⟨α, hα, hnotint⟩ := hasRealMultiplication_iff.mp h
  obtain ⟨h1, h2⟩ := mem_pseudoLatticeEnd_iff_generators.mp hα
  obtain ⟨m, n, hm⟩ := mem_pseudoLattice_iff.mp h1
  obtain ⟨p, q, hp⟩ := mem_pseudoLattice_iff.mp h2
  have hn : n ≠ 0 := fun h0 ↦ hnotint m (by subst h0; simpa using hm)
  exact ⟨n, m - q, -p, hn, by push_cast; linear_combination θ * hm - hp⟩

/-- **Real Multiplication Characterization Theorem**: an irrational $\theta \in \mathbb{R}$ admits
real multiplication iff $a\theta^2 + b\theta + c = 0$ for some $a, b, c \in \mathbb{Z}$,
$a \neq 0$. -/
theorem hasRealMultiplication_iff_exists_quadratic {θ : ℝ} (hθ : Irrational θ) :
    HasRealMultiplication θ ↔ ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * θ ^ 2 + b * θ + c = 0 := by
  refine ⟨exists_quadratic_of_hasRealMultiplication, fun ⟨a, b, c, ha, heq⟩ ↦ ?_⟩
  rw [hasRealMultiplication_iff]
  refine ⟨(a : ℝ) * θ, mem_pseudoLatticeEnd_iff_generators.mpr
    ⟨mem_pseudoLattice_iff.mpr ⟨0, a, by simp⟩,
     mem_pseudoLattice_iff.mpr ⟨-c, -b, by push_cast; linarith⟩⟩, fun k hk ↦ ?_⟩
  exact ha (eq_zero_of_int_add_mul_eq_zero hθ (by push_cast; linarith :
    ((-k : ℤ) : ℝ) + (a : ℝ) * θ = 0)).2

/-- Polynomial formulation: an irrational $\theta$ admits real multiplication iff it is a root
of a degree-$2$ polynomial in $\mathbb{Z}[X]$. -/
theorem hasRealMultiplication_iff_exists_polynomial {θ : ℝ} (hθ : Irrational θ) :
    HasRealMultiplication θ ↔ ∃ f : Polynomial ℤ, f.natDegree = 2 ∧ Polynomial.aeval θ f = 0 := by
  rw [hasRealMultiplication_iff_exists_quadratic hθ]
  constructor
  · rintro ⟨a, b, c, ha, heq⟩
    refine ⟨Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c,
      ?_, ?_⟩
    · have h1 : (Polynomial.C a * Polynomial.X ^ 2 : Polynomial ℤ).natDegree = 2 :=
        Polynomial.natDegree_C_mul_X_pow 2 a ha
      have hlt : (Polynomial.C b * Polynomial.X + Polynomial.C c : Polynomial ℤ).natDegree <
          (Polynomial.C a * Polynomial.X ^ 2 : Polynomial ℤ).natDegree := by
        have hb : (Polynomial.C b * Polynomial.X : Polynomial ℤ).natDegree ≤ 1 :=
          (Polynomial.natDegree_C_mul_le b Polynomial.X).trans (by simp)
        have hc := Polynomial.natDegree_C c
        have hle := Polynomial.natDegree_add_le (Polynomial.C b * Polynomial.X) (Polynomial.C c)
        omega
      rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, h1]
    · rw [map_add, map_add, map_mul, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_C,
        Polynomial.aeval_C, Polynomial.aeval_X]; simpa using heq
  · rintro ⟨f, hdeg, hroot⟩
    refine ⟨f.coeff 2, f.coeff 1, f.coeff 0, fun h0 ↦ ?_, ?_⟩
    · have hlc : f.leadingCoeff ≠ 0 := fun h ↦ by
        rw [Polynomial.leadingCoeff_eq_zero] at h; subst h; simp at hdeg
      rw [Polynomial.leadingCoeff, hdeg] at hlc; exact hlc h0
    · have hsum := Polynomial.as_sum_range_C_mul_X_pow f
      rw [hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
      rw [hsum, map_add, map_add, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X] at hroot
      simp only [pow_zero, mul_one, pow_one, eq_intCast] at hroot; linarith

/-- For any $D \in \mathbb{N}$, $\mathrm{End}(\Lambda_{\sqrt{D}}) = \Lambda_{\sqrt{D}}$ as sets. -/
theorem pseudoLatticeEnd_sqrt (D : ℕ) :
    (pseudoLatticeEnd (Real.sqrt D) : Set ℝ) = (pseudoLattice (Real.sqrt D) : Set ℝ) :=
  pseudoLatticeEnd_eq_pseudoLattice_of_monic_quadratic (c := (D : ℤ)) (t := 0)
    (by simp [Real.sq_sqrt (Nat.cast_nonneg D)])

/-- For any $D \in \mathbb{N}$, $\sqrt{D} \in \mathrm{End}(\Lambda_{\sqrt{D}})$. -/
theorem sqrt_mem_pseudoLatticeEnd (D : ℕ) : Real.sqrt D ∈ pseudoLatticeEnd (Real.sqrt D) :=
  (pseudoLatticeEnd_eq_pseudoLattice_iff (Real.sqrt D)).mp (pseudoLatticeEnd_sqrt D)

/-- Whenever $\sqrt{D}$ is irrational, $\sqrt{D}$ admits real multiplication. -/
theorem hasRealMultiplication_sqrt {D : ℕ} (hD : Irrational (Real.sqrt D)) :
    HasRealMultiplication (Real.sqrt D) :=
  hasRealMultiplication_iff.mpr
    ⟨Real.sqrt D, sqrt_mem_pseudoLatticeEnd D, fun n hn ↦ hD ⟨n, by simpa using hn⟩⟩

/-- For any $D \equiv 1 \pmod{4}$,
$\mathrm{End}(\Lambda_{(1 + \sqrt{D})/2}) = \Lambda_{(1 + \sqrt{D})/2}$ as sets. -/
theorem pseudoLatticeEnd_half_one_add_sqrt {D : ℕ} (hD : D % 4 = 1) :
    (pseudoLatticeEnd ((1 + Real.sqrt D) / 2) : Set ℝ) =
      (pseudoLattice ((1 + Real.sqrt D) / 2) : Set ℝ) := by
  have hD_eq : (D : ℝ) = 4 * ((D / 4 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : D = 4 * (D / 4) + 1)
  apply pseudoLatticeEnd_eq_pseudoLattice_of_monic_quadratic (c := ((D / 4 : ℕ) : ℤ)) (t := 1)
  have hsq : Real.sqrt D ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
  simp only [Int.cast_natCast, Int.cast_one, one_mul]
  linear_combination (1 / 4 : ℝ) * hsq + (1 / 4 : ℝ) * hD_eq

/-- Whenever $D \equiv 1 \pmod{4}$ and $\sqrt{D}$ is irrational, $(1 + \sqrt{D})/2$ admits
real multiplication. -/
theorem hasRealMultiplication_half_one_add_sqrt {D : ℕ} (hD : D % 4 = 1)
    (hirr : Irrational (Real.sqrt D)) : HasRealMultiplication ((1 + Real.sqrt D) / 2) := by
  have hω_irr : Irrational ((1 + Real.sqrt D) / 2) := by
    simpa [div_eq_mul_inv] using (hirr.ratCast_add 1).div_ratCast (by norm_num : (2 : ℚ) ≠ 0)
  have hmem : (1 + Real.sqrt D) / 2 ∈ pseudoLatticeEnd ((1 + Real.sqrt D) / 2) :=
    (pseudoLatticeEnd_eq_pseudoLattice_iff _).mp (pseudoLatticeEnd_half_one_add_sqrt hD)
  exact hasRealMultiplication_iff.mpr
    ⟨(1 + Real.sqrt D) / 2, hmem, fun n hn ↦ hω_irr ⟨n, by simpa using hn⟩⟩

/-! ### 3. $\mathrm{GL}_2(\mathbb{Z})$ Möbius Action and Homothety Equivalence -/

/-- Möbius fractional linear action of $g \in \mathrm{GL}_2(\mathbb{Z})$ on $\theta \in \mathbb{R}$,
given by $g \cdot \theta = (g_{00}\theta + g_{01}) / (g_{10}\theta + g_{11})$. -/
@[expose]
noncomputable def mobiusAction (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) (θ : ℝ) : ℝ :=
  ((g.1 0 0 : ℝ) * θ + g.1 0 1) / ((g.1 1 0 : ℝ) * θ + g.1 1 1)

/-- Definitional unfolding of `mobiusAction`. -/
theorem mobiusAction_def (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) (θ : ℝ) :
    mobiusAction g θ = ((g.1 0 0 : ℝ) * θ + g.1 0 1) / ((g.1 1 0 : ℝ) * θ + g.1 1 1) := rfl

private theorem gl_det_sq_eq_one (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) ^ 2 = 1 := by
  have hunit : IsUnit g.1.det := (Matrix.GeneralLinearGroup.det g).isUnit
  rw [Matrix.det_fin_two g.1] at hunit
  rcases Int.isUnit_iff.mp hunit with h | h <;> simp [h]

private theorem gl_det_ne_zero (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 ≠ 0 := fun h ↦ by
  have hsq := gl_det_sq_eq_one g; rw [h] at hsq; norm_num at hsq

/-- For $g \in \mathrm{GL}_2(\mathbb{Z})$ and irrational $\theta$, the denominator
$g_{10}\theta + g_{11}$ is nonzero. -/
theorem mobiusDenom_ne_zero (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) {θ : ℝ}
    (hθ : Irrational θ) : (g.1 1 0 : ℝ) * θ + g.1 1 1 ≠ 0 := fun h ↦ by
  obtain ⟨hd, hc⟩ := eq_zero_of_int_add_mul_eq_zero hθ
    (by linarith : (g.1 1 1 : ℝ) + (g.1 1 0 : ℝ) * θ = 0)
  exact gl_det_ne_zero g (by simp [hc, hd])

/-- The Möbius action of $\mathrm{GL}_2(\mathbb{Z})$ preserves irrationality. -/
theorem irrational_mobiusAction (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) {θ : ℝ}
    (hθ : Irrational θ) : Irrational (mobiusAction g θ) := by
  rintro ⟨q, hq⟩
  have hden : (g.1 1 0 : ℝ) * θ + g.1 1 1 ≠ 0 := mobiusDenom_ne_zero g hθ
  have heq : (g.1 0 0 : ℝ) * θ + g.1 0 1 = (q : ℝ) * ((g.1 1 0 : ℝ) * θ + g.1 1 1) := by
    rw [mobiusAction_def, eq_div_iff hden] at hq; exact hq.symm
  let denomQ : ℚ := (g.1 0 0 : ℚ) - q * (g.1 1 0 : ℚ)
  let numerQ : ℚ := q * (g.1 1 1 : ℚ) - (g.1 0 1 : ℚ)
  by_cases hdenQ : denomQ = 0
  · have hlin : (g.1 0 0 : ℝ) - (q : ℝ) * (g.1 1 0 : ℝ) = 0 := by
      simpa [denomQ] using (by exact_mod_cast hdenQ : (denomQ : ℝ) = 0)
    have hnumR : (q : ℝ) * (g.1 1 1 : ℝ) - (g.1 0 1 : ℝ) = 0 := by
      linear_combination -heq + θ * hlin
    have hdetR : (g.1 0 0 : ℝ) * (g.1 1 1 : ℝ) - (g.1 0 1 : ℝ) * (g.1 1 0 : ℝ) = 0 := by
      linear_combination (g.1 1 1 : ℝ) * hlin + (g.1 1 0 : ℝ) * hnumR
    exact gl_det_ne_zero g (by exact_mod_cast hdetR)
  · refine hθ ⟨numerQ / denomQ, ?_⟩
    have hdenR : (denomQ : ℝ) ≠ 0 := by exact_mod_cast hdenQ
    push_cast [denomQ, numerQ]; rw [div_eq_iff (by simpa [denomQ] using hdenR)]; linarith

/-- The identity matrix acts trivially under `mobiusAction`. -/
@[simp]
theorem mobiusAction_one (θ : ℝ) : mobiusAction 1 θ = θ := by simp [mobiusAction_def]

/-- Group action law on irrational numbers: $(g h) \cdot \theta = g \cdot (h \cdot \theta)$. -/
theorem mobiusAction_mul (g h : Matrix.GeneralLinearGroup (Fin 2) ℤ) {θ : ℝ}
    (hθ : Irrational θ) : mobiusAction (g * h) θ = mobiusAction g (mobiusAction h θ) := by
  have hh := mobiusDenom_ne_zero h hθ
  have hgh := mobiusDenom_ne_zero (g * h) hθ
  have hentry : ∀ i j : Fin 2, (g * h).1 i j = g.1 i 0 * h.1 0 j + g.1 i 1 * h.1 1 j :=
    fun i j ↦ by change (g.1 * h.1) i j = _; rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hg_den := mobiusDenom_ne_zero g (irrational_mobiusAction h hθ)
  simp only [mobiusAction_def] at hg_den ⊢
  rw [hentry 0 0, hentry 0 1, hentry 1 0, hentry 1 1]
  rw [hentry 1 0, hentry 1 1] at hgh
  push_cast at hgh ⊢; field_simp [hh, hgh, hg_den]; ring

/-- Left cancellation of `mobiusAction` by $g^{-1}$ on irrational numbers. -/
theorem mobiusAction_inv_mul (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) {θ : ℝ}
    (hθ : Irrational θ) : mobiusAction g⁻¹ (mobiusAction g θ) = θ := by
  rw [← mobiusAction_mul g⁻¹ g hθ, inv_mul_cancel, mobiusAction_one]

/-- Right cancellation of `mobiusAction` by $g^{-1}$ on irrational numbers. -/
theorem mobiusAction_mul_inv (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) {θ : ℝ}
    (hθ : Irrational θ) : mobiusAction g (mobiusAction g⁻¹ θ) = θ := by
  rw [← mobiusAction_mul g g⁻¹ hθ, mul_inv_cancel, mobiusAction_one]

/-- Explicit homothety: multiplying by $c = g_{10}\theta + g_{11}$ identifies
$\Lambda_{g \cdot \theta}$ with $\Lambda_\theta$. -/
theorem mem_pseudoLattice_mobiusAction_iff (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) {θ : ℝ}
    (hθ : Irrational θ) (x : ℝ) :
    x ∈ pseudoLattice (mobiusAction g θ) ↔
      ((g.1 1 0 : ℝ) * θ + g.1 1 1) * x ∈ pseudoLattice θ := by
  set c : ℝ := (g.1 1 0 : ℝ) * θ + g.1 1 1
  have hc : c ≠ 0 := mobiusDenom_ne_zero g hθ
  have hmul : c * mobiusAction g θ = (g.1 0 0 : ℝ) * θ + g.1 0 1 := by
    rw [mobiusAction_def, mul_div_cancel₀ _ hc]
  simp only [mem_pseudoLattice_iff]
  refine ⟨fun ⟨m, n, h⟩ ↦ ⟨m * g.1 1 1 + n * g.1 0 1, m * g.1 1 0 + n * g.1 0 0, by
    rw [← h]; push_cast; linear_combination -(n : ℝ) * hmul⟩, fun ⟨u, v, huv⟩ ↦ ?_⟩
  set ε : ℤ := g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0
  have hε : ε * ε = 1 := by simpa [ε, sq] using gl_det_sq_eq_one g
  set m : ℤ := ε * (g.1 0 0 * u - g.1 0 1 * v)
  set n : ℤ := ε * (g.1 1 1 * v - g.1 1 0 * u)
  refine ⟨m, n, mul_left_cancel₀ hc ?_⟩
  have hmR : (m : ℝ) * g.1 1 1 + n * g.1 0 1 = u := by
    exact_mod_cast (by linear_combination u * hε : m * g.1 1 1 + n * g.1 0 1 = u)
  have hnR : (m : ℝ) * g.1 1 0 + n * g.1 0 0 = v := by
    exact_mod_cast (by linear_combination v * hε : m * g.1 1 0 + n * g.1 0 0 = v)
  linear_combination (n : ℝ) * hmul + hmR + θ * hnR + huv

/-- **Fundamental Homothety / Morita Equivalence Theorem** (Rieffel--Manin): for irrational
$\theta$ and any $\theta' \in \mathbb{R}$, $\Lambda_{\theta'}$ and $\Lambda_\theta$ are
homothetic ($c\Lambda_{\theta'} = \Lambda_\theta$ for some $c \neq 0$) iff
$\theta' = g \cdot \theta$ for some $g \in \mathrm{GL}_2(\mathbb{Z})$. (Either condition
automatically forces $\theta'$ to be irrational.) -/
theorem exists_homothety_iff_exists_mobiusAction {θ θ' : ℝ} (hθ : Irrational θ) :
    (∃ c : ℝ, c ≠ 0 ∧ ∀ x : ℝ, x ∈ pseudoLattice θ' ↔ c * x ∈ pseudoLattice θ) ↔
      ∃ g : Matrix.GeneralLinearGroup (Fin 2) ℤ, mobiusAction g θ = θ' := by
  refine ⟨fun ⟨c, hc, hhom⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ hg ▸
    ⟨(g.1 1 0 : ℝ) * θ + g.1 1 1, mobiusDenom_ne_zero g hθ,
      mem_pseudoLattice_mobiusAction_iff g hθ⟩⟩
  obtain ⟨d, c₀, hc_eq⟩ := mem_pseudoLattice_iff.mp ((hhom 1).mp (one_mem_pseudoLattice θ'))
  obtain ⟨b, a, hct_eq⟩ := mem_pseudoLattice_iff.mp ((hhom θ').mp (self_mem_pseudoLattice θ'))
  obtain ⟨d', c₀', hd'⟩ := mem_pseudoLattice_iff.mp
    ((hhom c⁻¹).mpr (by rw [mul_inv_cancel₀ hc]; exact one_mem_pseudoLattice θ))
  obtain ⟨b', a', hb'⟩ := mem_pseudoLattice_iff.mp ((hhom (c⁻¹ * θ)).mpr
    (by rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]; exact self_mem_pseudoLattice θ))
  have hc1 : (d : ℝ) + c₀ * θ = c := by simpa using hc_eq
  have hmul1 : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  obtain ⟨h11, h10⟩ := eq_of_int_add_mul_eq hθ (by
    push_cast; linear_combination (d' : ℝ) * hc1 + (c₀' : ℝ) * hct_eq - c * hd'.symm + hmul1 :
    ((d' * d + c₀' * b : ℤ) : ℝ) + ((d' * c₀ + c₀' * a : ℤ) : ℝ) * θ = (1 : ℤ) + (0 : ℤ) * θ)
  obtain ⟨h01, h00⟩ := eq_of_int_add_mul_eq hθ (by
    push_cast; linear_combination (b' : ℝ) * hc1 + (a' : ℝ) * hct_eq - c * hb'.symm + θ * hmul1 :
    ((b' * d + a' * b : ℤ) : ℝ) + ((b' * c₀ + a' * a : ℤ) : ℝ) * θ = (0 : ℤ) + (1 : ℤ) * θ)
  set ε : ℤ := a * d - b * c₀
  have hdet_mul : ε * (a' * d' - b' * c₀') = 1 := by
    calc (a * d - b * c₀) * (a' * d' - b' * c₀')
        = (b' * c₀ + a' * a) * (d' * d + c₀' * b) -
            (b' * d + a' * b) * (d' * c₀ + c₀' * a) := by ring
      _ = 1 := by rw [h00, h11, h01, h10]; norm_num
  have hε_unit : IsUnit ε := ⟨⟨ε, a' * d' - b' * c₀', hdet_mul, by linarith⟩, rfl⟩
  have hε_exp : ε * (a * d - b * c₀) = 1 := by
    rcases Int.isUnit_iff.mp hε_unit with h | h <;> rw [show a * d - b * c₀ = ε from rfl, h] <;>
      norm_num
  let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a | 0, 1 => b | 1, 0 => c₀ | 1, 1 => d
  let M' : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => ε * d | 0, 1 => -(ε * b) | 1, 0 => -(ε * c₀) | 1, 1 => ε * a
  have hMM' : M * M' = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [Matrix.one_apply_eq]; change a * (ε * d) + b * -(ε * c₀) = 1; linear_combination hε_exp
    · rw [Matrix.one_apply_ne (by decide)]; change a * -(ε * b) + b * (ε * a) = 0; ring
    · rw [Matrix.one_apply_ne (by decide)]; change c₀ * (ε * d) + d * -(ε * c₀) = 0; ring
    · rw [Matrix.one_apply_eq]; change c₀ * -(ε * b) + d * (ε * a) = 1; linear_combination hε_exp
  have hM'M : M' * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [Matrix.one_apply_eq]; change (ε * d) * a + -(ε * b) * c₀ = 1; linear_combination hε_exp
    · rw [Matrix.one_apply_ne (by decide)]; change (ε * d) * b + -(ε * b) * d = 0; ring
    · rw [Matrix.one_apply_ne (by decide)]; change -(ε * c₀) * a + (ε * a) * c₀ = 0; ring
    · rw [Matrix.one_apply_eq]; change -(ε * c₀) * b + (ε * a) * d = 1; linear_combination hε_exp
  refine ⟨⟨M, M', hMM', hM'M⟩, ?_⟩
  change ((a : ℝ) * θ + b) / ((c₀ : ℝ) * θ + d) = θ'
  rw [show (a : ℝ) * θ + b = c * θ' by linarith, show (c₀ : ℝ) * θ + d = c by linarith,
    mul_div_cancel_left₀ _ hc]

/-- Positive-scale homothety equivalence: any homothety between $\Lambda_{\theta'}$ and
$\Lambda_\theta$ may be chosen with $c > 0$. -/
theorem exists_pos_homothety_iff_exists_mobiusAction {θ θ' : ℝ} (hθ : Irrational θ) :
    (∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, x ∈ pseudoLattice θ' ↔ c * x ∈ pseudoLattice θ) ↔
      ∃ g : Matrix.GeneralLinearGroup (Fin 2) ℤ, mobiusAction g θ = θ' := by
  rw [← exists_homothety_iff_exists_mobiusAction hθ]
  exact ⟨fun ⟨c, hc, h⟩ ↦ ⟨c, hc.ne', h⟩, fun ⟨c, hc, h⟩ ↦ (lt_or_gt_of_ne hc).elim
    (fun hlt ↦ ⟨-c, neg_pos.mpr hlt, fun x ↦ by rw [h x, neg_mul, AddSubgroup.neg_mem_iff]⟩)
    (fun hgt ↦ ⟨c, hgt, h⟩)⟩

/-- Every $\mathrm{GL}_2(\mathbb{Z})$ Möbius equivalence induces an order-preserving homothety
between $\Lambda_{g \cdot \theta}^+$ and $\Lambda_\theta^+$. -/
theorem exists_pos_cone_homothety_of_mobiusAction (g : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    {θ : ℝ} (hθ : Irrational θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, x ∈ pseudoLatticePos (mobiusAction g θ) ↔
      c * x ∈ pseudoLatticePos θ :=
  let ⟨c, hc, hhom⟩ := (exists_pos_homothety_iff_exists_mobiusAction hθ).mpr ⟨g, rfl⟩
  ⟨c, hc, mem_pseudoLatticePos_iff_of_homothety_pos hc hhom⟩

/-- Homothetic pseudo-lattices have identical endomorphism rings. -/
theorem pseudoLatticeEnd_eq_of_homothety {θ θ' c : ℝ} (hc : c ≠ 0)
    (h : ∀ x : ℝ, x ∈ pseudoLattice θ' ↔ c * x ∈ pseudoLattice θ) :
    pseudoLatticeEnd θ' = pseudoLatticeEnd θ := by
  ext α; simp only [mem_pseudoLatticeEnd_iff]
  refine ⟨fun hα y hy ↦ ?_, fun hα x hx ↦ ?_⟩
  · have hy' : c⁻¹ * y ∈ pseudoLattice θ' := by
      rw [h, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]; exact hy
    have hmul := (h (α * (c⁻¹ * y))).mp (hα (c⁻¹ * y) hy')
    rwa [show c * (α * (c⁻¹ * y)) = α * y by field_simp [hc]] at hmul
  · rw [h] at hx ⊢; rw [show c * (α * x) = α * (c * x) by ring]; exact hα (c * x) hx

/-- **Endomorphism Ring Invariance Theorem**: $\mathrm{End}(\Lambda_{g \cdot \theta}) =
\mathrm{End}(\Lambda_\theta)$ for all $g \in \mathrm{GL}_2(\mathbb{Z})$ and irrational
$\theta$. -/
theorem pseudoLatticeEnd_mobiusAction (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) {θ : ℝ}
    (hθ : Irrational θ) : pseudoLatticeEnd (mobiusAction g θ) = pseudoLatticeEnd θ :=
  pseudoLatticeEnd_eq_of_homothety (mobiusDenom_ne_zero g hθ)
    (mem_pseudoLattice_mobiusAction_iff g hθ)

/-- Real multiplication is invariant under the $\mathrm{GL}_2(\mathbb{Z})$ Möbius action. -/
theorem hasRealMultiplication_mobiusAction_iff (g : Matrix.GeneralLinearGroup (Fin 2) ℤ)
    {θ : ℝ} (hθ : Irrational θ) :
    HasRealMultiplication (mobiusAction g θ) ↔ HasRealMultiplication θ := by
  simp only [hasRealMultiplication_def, pseudoLatticeEnd_mobiusAction g hθ]

/-- Specialization of endomorphism ring invariance to $\mathrm{SL}_2(\mathbb{Z})$. -/
theorem pseudoLatticeEnd_slAction (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) {θ : ℝ}
    (hθ : Irrational θ) :
    pseudoLatticeEnd (mobiusAction (Matrix.SpecialLinearGroup.toGL g) θ) = pseudoLatticeEnd θ :=
  pseudoLatticeEnd_mobiusAction (Matrix.SpecialLinearGroup.toGL g) hθ

/-! ### 4. Concrete Examples and Non-Examples -/

/-- For every rational slope $q \in \mathbb{Q}$, every endomorphism of $\Lambda_q$ is an integer. -/
theorem pseudoLatticeEnd_rat (q : ℚ) :
    ∀ α ∈ pseudoLatticeEnd (q : ℝ), ∃ n : ℤ, (n : ℝ) = α := fun α hα ↦ by
  have hd_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hmul : α * (q.den : ℝ)⁻¹ ∈ pseudoLattice (q : ℝ) :=
    hα _ (by rw [pseudoLattice_rat q]; exact AddSubgroup.mem_zmultiples _)
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp ((pseudoLattice_rat q) ▸ hmul)
  exact ⟨n, mul_right_cancel₀ (inv_ne_zero hd_ne) (by simpa [zsmul_eq_mul] using hn)⟩

/-- For every rational slope $q \in \mathbb{Q}$, $\mathrm{End}(\Lambda_q) = \bot$. -/
theorem pseudoLatticeEnd_rat_eq_bot (q : ℚ) : pseudoLatticeEnd (q : ℝ) = ⊥ :=
  le_antisymm (fun α hα ↦ Subring.mem_bot.mpr (pseudoLatticeEnd_rat q α hα)) bot_le

/-- No rational number admits real multiplication. -/
theorem not_hasRealMultiplication_rat (q : ℚ) : ¬ HasRealMultiplication (q : ℝ) := by
  rw [hasRealMultiplication_iff_end_ne_bot]; exact not_not.mpr (pseudoLatticeEnd_rat_eq_bot q)

/-- The slope $0$ does not admit real multiplication. -/
theorem not_hasRealMultiplication_zero : ¬ HasRealMultiplication (0 : ℝ) := by
  simpa using not_hasRealMultiplication_rat 0

/-- For $D \in \mathbb{N}$, $\sqrt{D}$ admits real multiplication iff $D$ is not a square. -/
theorem hasRealMultiplication_sqrt_iff (D : ℕ) :
    HasRealMultiplication (Real.sqrt D) ↔ ¬ IsSquare D := by
  refine ⟨fun hRM ⟨r, hr⟩ ↦ ?_, fun hnsq ↦
    hasRealMultiplication_sqrt (irrational_sqrt_natCast_iff.mpr hnsq)⟩
  have hsqrt : Real.sqrt D = ((r : ℚ) : ℝ) := by
    rw [show (D : ℝ) = (r : ℝ) * (r : ℝ) by exact_mod_cast hr,
      Real.sqrt_mul_self (Nat.cast_nonneg r)]; simp
  exact hsqrt ▸ not_hasRealMultiplication_rat r <| hsqrt ▸ hRM

/-- $\sqrt{2}$ admits real multiplication. -/
theorem hasRealMultiplication_sqrt_two : HasRealMultiplication (Real.sqrt 2) :=
  hasRealMultiplication_sqrt irrational_sqrt_two

/-- $\sqrt{15}$ admits real multiplication. -/
theorem hasRealMultiplication_sqrt_fifteen : HasRealMultiplication (Real.sqrt 15) := by
  simpa using (hasRealMultiplication_sqrt_iff 15).mpr fun ⟨r, hr⟩ ↦ by
    rcases le_or_gt r 3 with h | h <;> nlinarith

/-- The golden ratio $(1 + \sqrt{5})/2$ admits real multiplication. -/
theorem hasRealMultiplication_goldenRatio : HasRealMultiplication ((1 + Real.sqrt 5) / 2) :=
  hasRealMultiplication_half_one_add_sqrt (D := 5) (by decide) <|
    irrational_sqrt_natCast_iff.mpr fun ⟨r, hr⟩ ↦ by rcases le_or_gt r 2 with h | h <;> nlinarith

private lemma even_of_cube_even {n : ℕ} (h : n ^ 3 % 2 = 0) : n % 2 = 0 := by
  by_contra hodd; obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  have : (2 * k + 1) ^ 3 = 2 * (4 * k ^ 3 + 6 * k ^ 2 + 3 * k) + 1 := by ring
  omega

private lemma eq_zero_of_nat_cube_eq_two_mul_cube :
    ∀ y x : ℕ, x ^ 3 = 2 * y ^ 3 → x = 0 ∧ y = 0 := fun y ↦ by
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    intro x hxy; by_cases hy : y = 0
    · subst hy; exact ⟨(pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (by simpa using hxy), rfl⟩
    · have hx : x % 2 = 0 := even_of_cube_even (by omega)
      have hy3 : y ^ 3 = 4 * (x / 2) ^ 3 := by
        have : (2 * (x / 2)) ^ 3 = 2 * y ^ 3 := by rwa [show 2 * (x / 2) = x by omega]
        linarith
      have hy2 : y % 2 = 0 := even_of_cube_even (by omega)
      have hsmall : (x / 2) ^ 3 = 2 * (y / 2) ^ 3 := by
        have : (2 * (y / 2)) ^ 3 = 4 * (x / 2) ^ 3 := by rwa [show 2 * (y / 2) = y by omega]
        linarith
      have := (ih (y / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hy) (by decide)) (x / 2) hsmall).2
      omega

private lemma eq_zero_of_int_cube_eq_two_mul_cube {x y : ℤ} (h : x ^ 3 = 2 * y ^ 3) :
    x = 0 ∧ y = 0 := by
  have habs : x.natAbs ^ 3 = 2 * y.natAbs ^ 3 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs h
  obtain ⟨hx, hy⟩ := eq_zero_of_nat_cube_eq_two_mul_cube y.natAbs x.natAbs habs
  exact ⟨Int.natAbs_eq_zero.mp hx, Int.natAbs_eq_zero.mp hy⟩

private lemma cbrt_two_cube : ((2 : ℝ) ^ ((3 : ℝ)⁻¹)) ^ 3 = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- The real cube root $\sqrt[3]{2} = 2^{1/3}$ is irrational. -/
theorem irrational_cbrt_two : Irrational ((2 : ℝ) ^ ((3 : ℝ)⁻¹)) := fun ⟨q, hq⟩ ↦ by
  have hcubeQ : q ^ 3 = 2 := by exact_mod_cast (hq ▸ cbrt_two_cube : (q : ℝ) ^ 3 = 2)
  have hzQ : (q.num : ℚ) ^ 3 = 2 * (q.den : ℚ) ^ 3 := by rw [← Rat.mul_den_eq_num, mul_pow, hcubeQ]
  exact q.den_pos.ne' (Int.ofNat_eq_zero.mp
    (eq_zero_of_int_cube_eq_two_mul_cube (by exact_mod_cast hzQ)).2)

/-- The irrational number $\sqrt[3]{2} = 2^{1/3}$ does not admit real multiplication. -/
theorem not_hasRealMultiplication_cbrt_two : ¬ HasRealMultiplication ((2 : ℝ) ^ ((3 : ℝ)⁻¹)) := by
  set θ : ℝ := (2 : ℝ) ^ ((3 : ℝ)⁻¹); intro hRM
  obtain ⟨a, b, c, ha, heq⟩ :=
    (hasRealMultiplication_iff_exists_quadratic irrational_cbrt_two).mp hRM
  have heq2 : (b : ℝ) * θ ^ 2 + c * θ + 2 * a = 0 := by
    linear_combination θ * heq - (a : ℝ) * cbrt_two_cube
  obtain ⟨hbc, hb2⟩ := eq_zero_of_int_add_mul_eq_zero irrational_cbrt_two (by
    push_cast; linear_combination (b : ℝ) * heq - (a : ℝ) * heq2 :
    ((b * c - 2 * a ^ 2 : ℤ) : ℝ) + ((b ^ 2 - a * c : ℤ) : ℝ) * θ = 0)
  exact ha (eq_zero_of_int_cube_eq_two_mul_cube (by linear_combination b * hb2 + a * hbc)).2

/-- The endomorphism ring of $\Lambda_{\sqrt[3]{2}}$ is $\bot$ (only the integers $\mathbb{Z}$). -/
theorem pseudoLatticeEnd_cbrt_two_eq_bot : pseudoLatticeEnd ((2 : ℝ) ^ ((3 : ℝ)⁻¹)) = ⊥ :=
  by_contra fun hne ↦
    not_hasRealMultiplication_cbrt_two ((hasRealMultiplication_iff_end_ne_bot _).mpr hne)

end TauCeti.QuadraticOrder
