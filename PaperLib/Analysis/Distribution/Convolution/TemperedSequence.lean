module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Tempered Sequences and Polynomial-Growth Convolution Algebra on `ℤ`

This module formalizes the commutative unital $\mathbb{C}$-algebra $\mathcal{S}'(\mathbb{Z})$ of
polynomially bounded bilateral complex sequences (`PaperLib.TemperedSequence`), its canonical
realization as a unital subalgebra of $\mathbb{Z} \to \mathbb{C}$
(`PaperLib.TemperedSequence.toSubalgebra`), the dominating polynomial weight family
$\{n \mapsto (2 + |n|)^k \mid k \ge 1\}$ (`PaperLib.TemperedSequence.growthFamily`), and closedness
and discreteness of the integer lattice $\mathbb{Z} \hookrightarrow \mathbb{C}$.

## Main declarations

* `PaperLib.TemperedSequence`: bilateral complex sequences $a : \mathbb{Z} \to \mathbb{C}$
  satisfying $\|a(n)\| \le (2 + |n|)^k$ for some $k \ge 1$, equipped with pointwise `CommRing` and
  `Algebra ℂ` structures.
* `PaperLib.TemperedSequence.ofBounded`: constructor embedding uniformly bounded sequences into
  `PaperLib.TemperedSequence`.
* `PaperLib.TemperedSequence.toSubalgebra`, `PaperLib.TemperedSequence.equivSubalgebra`: the
  canonical unital $\mathbb{C}$-subalgebra of $\mathbb{Z} \to \mathbb{C}$ and algebra isomorphism
  `PaperLib.TemperedSequence ≃ₐ[ℂ] PaperLib.TemperedSequence.toSubalgebra`.
* `PaperLib.TemperedSequence.growthFamily`, `PaperLib.TemperedSequence.coe_toSubalgebra_eq`: the
  polynomial weight family $H = \{n \mapsto (2 + |n|)^k \mid k \ge 1\}$ and characterization of
  `PaperLib.TemperedSequence.toSubalgebra`.
* `PaperLib.TemperedSequence.intCastSeq`, `PaperLib.TemperedSequence.isClosed_range_intCast`,
  `PaperLib.TemperedSequence.discreteTopology_range_intCast`,
  `PaperLib.TemperedSequence.finite_preimage_intCast`: the sequence $n \mapsto (n : \mathbb{C})$
  and closedness, discreteness, and finite fibers of $\mathbb{Z} \hookrightarrow \mathbb{C}$.
-/

public noncomputable section

namespace PaperLib

/-- Bilateral complex sequences `a : ℤ → ℂ` of polynomial growth (`𝓢'(ℤ)`). -/
@[ext] structure TemperedSequence where
  /-- The underlying bilateral sequence `ℤ → ℂ`. -/
  toFun : ℤ → ℂ
  /-- Polynomial growth bound `‖toFun n‖ ≤ (2 + |n|)^k` for some `k ≥ 1`. -/
  exists_growth_bound : ∃ k : ℕ, 1 ≤ k ∧ ∀ n : ℤ, ‖toFun n‖ ≤ (2 + (|n| : ℝ)) ^ k

end PaperLib

namespace PaperLib.TemperedSequence

/-- Coercion of a `TemperedSequence` to its underlying function `ℤ → ℂ`. -/
instance instFunLike : FunLike TemperedSequence ℤ ℂ where
  coe := toFun; coe_injective _ _ h := TemperedSequence.ext h

@[simp, grind =] theorem coe_mk (f : ℤ → ℂ)
    (hf : ∃ k : ℕ, 1 ≤ k ∧ ∀ n : ℤ, ‖f n‖ ≤ (2 + (|n| : ℝ)) ^ k) :
    ((⟨f, hf⟩ : TemperedSequence) : ℤ → ℂ) = f := rfl

@[simp, grind =] theorem mk_apply (f : ℤ → ℂ)
    (hf : ∃ k : ℕ, 1 ≤ k ∧ ∀ n : ℤ, ‖f n‖ ≤ (2 + (|n| : ℝ)) ^ k) (n : ℤ) :
    (⟨f, hf⟩ : TemperedSequence) n = f n := rfl

@[simp, grind =] theorem toFun_eq_coe (a : TemperedSequence) : a.toFun = a := rfl

private lemma two_le_base (n : ℤ) : (2 : ℝ) ≤ 2 + (|n| : ℝ) := by
  have : (0 : ℝ) ≤ (|n| : ℝ) := by exact_mod_cast abs_nonneg n
  linarith

private lemma one_le_base (n : ℤ) : (1 : ℝ) ≤ 2 + (|n| : ℝ) := one_le_two.trans (two_le_base n)

private lemma nat_le_two_pow : ∀ k : ℕ, (k : ℝ) ≤ (2 : ℝ) ^ k
  | 0 => by norm_num
  | k + 1 => by
    have ih := nat_le_two_pow k; have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
    push_cast; linarith [show (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k + (2 : ℝ) ^ k by ring]

private lemma two_pow_sum_le (k₁ k₂ : ℕ) (n : ℤ) :
    (2 + (|n| : ℝ)) ^ k₁ + (2 + (|n| : ℝ)) ^ k₂ ≤ (2 + (|n| : ℝ)) ^ (max k₁ k₂ + 1) := by
  have hb1 := one_le_base n; have hb2 := two_le_base n
  have h1 := pow_le_pow_right₀ hb1 (le_max_left k₁ k₂)
  have h2 := pow_le_pow_right₀ hb1 (le_max_right k₁ k₂)
  have hp : 0 ≤ (2 + (|n| : ℝ)) ^ max k₁ k₂ := pow_nonneg (zero_le_one.trans hb1) _
  rw [pow_succ']; nlinarith

private lemma exists_growth_const (c : ℂ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ n : ℤ, ‖c‖ ≤ (2 + (|n| : ℝ)) ^ k := by
  let k := max 1 (Nat.ceil ‖c‖); refine ⟨k, le_max_left 1 _, fun n ↦ ?_⟩
  exact ((Nat.le_ceil ‖c‖).trans (by exact_mod_cast le_max_right 1 (Nat.ceil ‖c‖))).trans
    ((nat_le_two_pow k).trans (pow_le_pow_left₀ (by positivity) (two_le_base n) k))

/-- Construct a `TemperedSequence` from any uniformly bounded sequence `f : ℤ → ℂ`. -/
@[expose] def ofBounded (f : ℤ → ℂ) {C : ℝ} (hC : ∀ n : ℤ, ‖f n‖ ≤ C) : TemperedSequence :=
  ⟨f, by
    obtain ⟨k, hk1, hk⟩ := exists_growth_const (C : ℂ); exact ⟨k, hk1, fun n ↦ (hC n).trans
      ((by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self C : C ≤ ‖(C : ℂ)‖).trans
        (hk n))⟩⟩

@[simp, grind =] theorem ofBounded_apply (f : ℤ → ℂ) {C : ℝ} (hC : ∀ n : ℤ, ‖f n‖ ≤ C) (n : ℤ) :
    ofBounded f hC n = f n := rfl

/-- The zero tempered sequence. -/
instance instZero : Zero TemperedSequence :=
  ⟨⟨0, ⟨1, le_rfl, fun n ↦ by rw [Pi.zero_apply, norm_zero, pow_one]; linarith [one_le_base n]⟩⟩⟩

/-- `TemperedSequence` is inhabited by `0`. -/
instance instInhabited : Inhabited TemperedSequence := ⟨0⟩

/-- Pointwise addition of tempered sequences. -/
instance instAdd : Add TemperedSequence := ⟨fun a b ↦ ⟨fun n ↦ a n + b n, by
    obtain ⟨k₁, _, hk₁⟩ := a.exists_growth_bound; obtain ⟨k₂, _, hk₂⟩ := b.exists_growth_bound
    exact ⟨max k₁ k₂ + 1, by omega, fun n ↦
      (norm_add_le _ _).trans ((add_le_add (hk₁ n) (hk₂ n)).trans (two_pow_sum_le k₁ k₂ n))⟩⟩⟩

/-- Pointwise negation of a tempered sequence. -/
instance instNeg : Neg TemperedSequence := ⟨fun a ↦ ⟨fun n ↦ -a n, by
    obtain ⟨k, hk1, hk⟩ := a.exists_growth_bound
    exact ⟨k, hk1, fun n ↦ by rw [norm_neg]; exact hk n⟩⟩⟩

/-- Pointwise subtraction of tempered sequences. -/
instance instSub : Sub TemperedSequence := ⟨fun a b ↦ ⟨fun n ↦ a n - b n, by
    obtain ⟨k, hk1, hk⟩ := (a + (-b)).exists_growth_bound
    exact ⟨k, hk1, fun n ↦ by rw [sub_eq_add_neg]; exact hk n⟩⟩⟩

/-- Pointwise scalar multiplication on `TemperedSequence` for any compatible scalar semiring. -/
instance instSMul {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    SMul R TemperedSequence :=
  ⟨fun r a ↦ ⟨fun n ↦ r • a n, by
    obtain ⟨k₁, _, hk₁⟩ := exists_growth_const (r • (1 : ℂ))
    obtain ⟨k₂, _, hk₂⟩ := a.exists_growth_bound
    exact ⟨k₁ + k₂, by omega, fun n ↦ by
      rw [← smul_one_mul, norm_mul, pow_add]
      exact mul_le_mul (hk₁ n) (hk₂ n) (norm_nonneg _) (by positivity)⟩⟩⟩

/-- The constant sequence `1` in `TemperedSequence`. -/
instance instOne : One TemperedSequence :=
  ⟨⟨1, ⟨1, le_rfl, fun n ↦ by rw [Pi.one_apply, norm_one, pow_one]; exact one_le_base n⟩⟩⟩

/-- Pointwise multiplication of tempered sequences. -/
instance instMul : Mul TemperedSequence := ⟨fun a b ↦ ⟨fun n ↦ a n * b n, by
    obtain ⟨k₁, _, hk₁⟩ := a.exists_growth_bound; obtain ⟨k₂, _, hk₂⟩ := b.exists_growth_bound
    exact ⟨k₁ + k₂, by omega, fun n ↦ by
      rw [norm_mul, pow_add]; exact mul_le_mul (hk₁ n) (hk₂ n) (norm_nonneg _) (by positivity)⟩⟩⟩

/-- Natural-number pointwise powers of a tempered sequence. -/
instance instNPow : Pow TemperedSequence ℕ := ⟨fun a m ↦ ⟨fun n ↦ a n ^ m, by
    obtain ⟨k, _, hk⟩ := a.exists_growth_bound; refine ⟨max 1 (k * m), le_max_left 1 _, fun n ↦ ?_⟩
    rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) (hk n) m).trans
      ((pow_mul _ k m).symm.trans_le (pow_le_pow_right₀ (one_le_base n) (le_max_right 1 _)))⟩⟩

/-- Canonical embedding of `ℕ` as constant sequences in `TemperedSequence`. -/
instance instNatCast : NatCast TemperedSequence :=
  ⟨fun m ↦ ⟨fun _ ↦ (m : ℂ), by exact exists_growth_const (m : ℂ)⟩⟩

/-- Canonical embedding of `ℤ` as constant sequences in `TemperedSequence`. -/
instance instIntCast : IntCast TemperedSequence :=
  ⟨fun m ↦ ⟨fun _ ↦ (m : ℂ), by exact exists_growth_const (m : ℂ)⟩⟩

@[simp, grind =] theorem zero_apply (n : ℤ) : (0 : TemperedSequence) n = 0 := rfl

@[simp, grind =] theorem add_apply (a b : TemperedSequence) (n : ℤ) : (a + b) n = a n + b n := rfl

@[simp, grind =] theorem neg_apply (a : TemperedSequence) (n : ℤ) : (-a) n = -a n := rfl

@[simp, grind =] theorem sub_apply (a b : TemperedSequence) (n : ℤ) : (a - b) n = a n - b n := rfl

@[simp, grind =] theorem smul_apply {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ]
    (r : R) (a : TemperedSequence) (n : ℤ) : (r • a) n = r • a n := rfl

@[simp, grind =] theorem one_apply (n : ℤ) : (1 : TemperedSequence) n = 1 := rfl

@[simp, grind =] theorem mul_apply (a b : TemperedSequence) (n : ℤ) : (a * b) n = a n * b n := rfl

/-- Additive commutative group structure on `TemperedSequence`. -/
instance instAddCommGroup : AddCommGroup TemperedSequence :=
  DFunLike.coe_injective.addCommGroup (⇑) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Module structure on `TemperedSequence` for any compatible scalar semiring. -/
instance instModule {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    Module R TemperedSequence :=
  DFunLike.coe_injective.module R ⟨⟨(⇑), rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- Compatibility of nested scalar actions on `TemperedSequence`. -/
instance instIsScalarTower {R S : Type*} [Semiring R] [Semiring S] [Module R ℂ] [Module S ℂ]
    [IsScalarTower R ℂ ℂ] [IsScalarTower S ℂ ℂ] [SMul R S] [IsScalarTower R S ℂ] :
    IsScalarTower R S TemperedSequence :=
  ⟨fun r s a ↦ TemperedSequence.ext (funext fun n ↦ smul_assoc r s (a n))⟩

/-- Commutativity of scalar actions on `TemperedSequence`. -/
instance instSMulCommClass {R S : Type*} [Semiring R] [Semiring S] [Module R ℂ] [Module S ℂ]
    [IsScalarTower R ℂ ℂ] [IsScalarTower S ℂ ℂ] [SMulCommClass R S ℂ] :
    SMulCommClass R S TemperedSequence :=
  ⟨fun r s a ↦ TemperedSequence.ext (funext fun n ↦ smul_comm r s (a n))⟩

/-- Commutative ring structure on `TemperedSequence` under pointwise operations. -/
instance instCommRing : CommRing TemperedSequence :=
  DFunLike.coe_injective.commRing (⇑) rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Unital `ℂ`-algebra structure on `TemperedSequence`. -/
instance instAlgebra : Algebra ℂ TemperedSequence := Algebra.ofModule'
    (fun r a ↦ TemperedSequence.ext (funext fun n ↦ by
      change (r • (1 : TemperedSequence)) n * a n = r • a n; simp [smul_apply, one_apply]))
    (fun r a ↦ TemperedSequence.ext (funext fun n ↦ by
      change a n * (r • (1 : TemperedSequence)) n = r • a n
      simp [smul_apply, one_apply, mul_comm]))

@[simp, grind =] theorem algebraMap_apply (c : ℂ) (n : ℤ) :
    (algebraMap ℂ TemperedSequence c) n = c := by
  simp [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply]

/-- `TemperedSequence` is nontrivial since `0 ≠ 1`. -/
instance instNontrivial : Nontrivial TemperedSequence :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg (fun a : TemperedSequence ↦ a 0) h)⟩⟩

/-- Canonical unital `ℂ`-subalgebra of `ℤ → ℂ` consisting of polynomially bounded sequences. -/
def toSubalgebra : Subalgebra ℂ (ℤ → ℂ) where
  carrier := {f : ℤ → ℂ | ∃ k : ℕ, 1 ≤ k ∧ ∀ n : ℤ, ‖f n‖ ≤ (2 + (|n| : ℝ)) ^ k}
  mul_mem' {f g} hf hg := (⟨f, hf⟩ * ⟨g, hg⟩ : TemperedSequence).exists_growth_bound
  one_mem' := (1 : TemperedSequence).exists_growth_bound
  add_mem' {f g} hf hg := (⟨f, hf⟩ + ⟨g, hg⟩ : TemperedSequence).exists_growth_bound
  zero_mem' := (0 : TemperedSequence).exists_growth_bound
  algebraMap_mem' c := by
    obtain ⟨k, hk1, hk⟩ := (algebraMap ℂ TemperedSequence c).exists_growth_bound
    exact ⟨k, hk1, fun n ↦ by simpa [algebraMap_apply] using hk n⟩

@[grind =] theorem mem_toSubalgebra_iff {f : ℤ → ℂ} :
    f ∈ toSubalgebra ↔ ∃ k : ℕ, 1 ≤ k ∧ ∀ n : ℤ, ‖f n‖ ≤ (2 + (|n| : ℝ)) ^ k := Iff.rfl

/-- Canonical `ℂ`-algebra isomorphism `TemperedSequence ≃ₐ[ℂ] TemperedSequence.toSubalgebra`. -/
@[expose] def equivSubalgebra : TemperedSequence ≃ₐ[ℂ] toSubalgebra where
  toFun a := ⟨a, mem_toSubalgebra_iff.mpr a.exists_growth_bound⟩
  invFun f := ⟨f.1, mem_toSubalgebra_iff.mp f.2⟩; left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := rfl; map_add' _ _ := rfl
  commutes' c := Subtype.ext (funext fun n ↦ algebraMap_apply c n)

@[simp, grind =] theorem coe_equivSubalgebra_apply (a : TemperedSequence) (n : ℤ) :
    ((equivSubalgebra a : ℤ → ℂ) n) = a n := rfl

/-- The dominating polynomial growth family `H = {n ↦ (2 + |n|)^k | k ≥ 1}` on `ℤ`. -/
def growthFamily : Set (ℤ → ℝ) :=
  {h : ℤ → ℝ | ∃ k : ℕ, 1 ≤ k ∧ h = fun n : ℤ ↦ (2 + (|n| : ℝ)) ^ k}

/-- Membership characterization for `TemperedSequence.growthFamily`. -/
theorem mem_growthFamily_iff {h : ℤ → ℝ} :
    h ∈ growthFamily ↔ ∃ k : ℕ, 1 ≤ k ∧ h = fun n : ℤ ↦ (2 + (|n| : ℝ)) ^ k := Iff.rfl

/-- Every function `h ∈ TemperedSequence.growthFamily` takes values in `[2, ∞)`. -/
theorem mem_growthFamily_apply_mem_Ici {h : ℤ → ℝ} (hh : h ∈ growthFamily) (n : ℤ) :
    h n ∈ Set.Ici (2 : ℝ) := by
  obtain ⟨k, hk1, rfl⟩ := hh
  exact (two_le_base n).trans ((pow_one _).symm.trans_le (pow_le_pow_right₀ (one_le_base n) hk1))

/-- Sum domination for `TemperedSequence.growthFamily`. -/
theorem exists_add_le_mem_growthFamily {h₁ h₂ : ℤ → ℝ}
    (hh₁ : h₁ ∈ growthFamily) (hh₂ : h₂ ∈ growthFamily) :
    ∃ h ∈ growthFamily, ∀ n : ℤ, h₁ n + h₂ n ≤ h n := by
  obtain ⟨k₁, _, rfl⟩ := hh₁; obtain ⟨k₂, _, rfl⟩ := hh₂
  exact ⟨_, ⟨max k₁ k₂ + 1, by omega, rfl⟩, two_pow_sum_le k₁ k₂⟩

/-- Product domination for `TemperedSequence.growthFamily`. -/
theorem exists_mul_le_mem_growthFamily {h₁ h₂ : ℤ → ℝ}
    (hh₁ : h₁ ∈ growthFamily) (hh₂ : h₂ ∈ growthFamily) :
    ∃ t ∈ growthFamily, ∀ n : ℤ, h₁ n * h₂ n ≤ t n := by
  obtain ⟨k₁, _, rfl⟩ := hh₁; obtain ⟨k₂, _, rfl⟩ := hh₂
  exact ⟨_, ⟨k₁ + k₂, by omega, rfl⟩, fun n ↦ by dsimp only; rw [pow_add]⟩

/-- Characterization of `TemperedSequence.toSubalgebra` via `growthFamily`. -/
theorem coe_toSubalgebra_eq :
    (toSubalgebra : Set (ℤ → ℂ)) = {f : ℤ → ℂ | ∃ h ∈ growthFamily, ∀ n : ℤ, ‖f n‖ ≤ h n} := by
  ext f; simp only [SetLike.mem_coe, mem_toSubalgebra_iff, Set.mem_ofPred_eq, mem_growthFamily_iff]
  exact ⟨fun ⟨k, hk1, hk⟩ ↦ ⟨_, ⟨k, hk1, rfl⟩, hk⟩, fun ⟨_, ⟨k, hk1, rfl⟩, hk⟩ ↦ ⟨k, hk1, hk⟩⟩

/-- The canonical discrete sequence `n ↦ (n : ℂ)` in `TemperedSequence`. -/
@[expose] def intCastSeq : TemperedSequence := ⟨fun n : ℤ ↦ (n : ℂ), ⟨1, le_rfl, fun n ↦ by
    rw [pow_one, Complex.norm_intCast]; linarith [abs_nonneg (n : ℝ)]⟩⟩

@[simp, grind =] theorem intCastSeq_apply (n : ℤ) : intCastSeq n = (n : ℂ) := rfl

/-- The discrete sequence `n ↦ (n : ℂ)` belongs to `TemperedSequence.toSubalgebra`. -/
theorem intCastSeq_mem_toSubalgebra : (fun n : ℤ ↦ (n : ℂ)) ∈ toSubalgebra :=
  intCastSeq.exists_growth_bound

/-- The range of `n ↦ (n : ℂ)` is closed in `ℂ`. -/
theorem isClosed_range_intCast : IsClosed (Set.range (fun n : ℤ ↦ (n : ℂ))) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro z hz
  let r : ℝ := max |z.im| |z.re - (round z.re : ℝ)|
  have hr : 0 < r := by
    by_contra! hle; have him : z.im = 0 := abs_nonpos_iff.mp ((le_max_left _ _).trans hle)
    have hre : z.re = (round z.re : ℝ) :=
      sub_eq_zero.mp (abs_nonpos_iff.mp ((le_max_right _ _).trans hle))
    exact hz ⟨round z.re, Complex.ext hre.symm him.symm⟩
  refine ⟨r, hr, fun w hw ⟨n, hn⟩ ↦ ?_⟩; subst hn
  rw [Metric.mem_ball, Complex.dist_eq, norm_sub_rev] at hw
  have h1 : |z.im| ≤ ‖z - (n : ℂ)‖ := by simpa using Complex.abs_im_le_norm (z - (n : ℂ))
  have h2 : |z.re - (round z.re : ℝ)| ≤ ‖z - (n : ℂ)‖ := by
    have hre_le : |z.re - (n : ℝ)| ≤ ‖z - (n : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm (z - (n : ℂ))
    by_cases hnm : n = round z.re
    · subst hnm; exact hre_le
    · have h1int : (1 : ℝ) ≤ |(round z.re : ℝ) - (n : ℝ)| := by
        rw [← Int.cast_sub, ← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hnm))
      have htri : |(round z.re : ℝ) - (n : ℝ)| ≤ |z.re - (round z.re : ℝ)| + |z.re - (n : ℝ)| := by
        calc |(round z.re : ℝ) - (n : ℝ)| =
              |(z.re - (n : ℝ)) - (z.re - (round z.re : ℝ))| := by ring_nf
          _ ≤ |z.re - (n : ℝ)| + |z.re - (round z.re : ℝ)| := abs_sub _ _
          _ = |z.re - (round z.re : ℝ)| + |z.re - (n : ℝ)| := add_comm _ _
      have hhalf := abs_sub_round z.re; linarith
  linarith [max_le h1 h2]

/-- The range of `n ↦ (n : ℂ)` is a discrete subspace of `ℂ`. -/
theorem discreteTopology_range_intCast : DiscreteTopology (Set.range (fun n : ℤ ↦ (n : ℂ))) := by
  rw [discreteTopology_iff_isOpen_singleton]; rintro ⟨_, n, rfl⟩; rw [isOpen_induced_iff]
  refine ⟨Metric.ball ((n : ℂ)) (1 / 2), Metric.isOpen_ball, ?_⟩
  ext ⟨_, m, rfl⟩; simp only [Set.mem_preimage, Metric.mem_ball, Set.mem_singleton_iff]
  refine ⟨fun hdist ↦ ?_, fun hmn ↦ ?_⟩
  · rw [Complex.dist_eq, ← Int.cast_sub, Complex.norm_intCast] at hdist
    have hlt : |(m - n : ℤ)| < 1 := by exact_mod_cast lt_trans hdist (by norm_num : (1 / 2 : ℝ) < 1)
    simp [show m = n by linarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2]]
  · simp [Int.cast_inj.mp (Subtype.ext_iff.mp hmn)]

/-- Every fiber `{n : ℤ | (n : ℂ) = z}` of `n ↦ (n : ℂ)` is finite. -/
theorem finite_preimage_intCast (z : ℂ) : {n : ℤ | (n : ℂ) = z}.Finite :=
  Set.Subsingleton.finite fun _ h₁ _ h₂ ↦ Int.cast_injective (h₁.trans h₂.symm)

end PaperLib.TemperedSequence

end
