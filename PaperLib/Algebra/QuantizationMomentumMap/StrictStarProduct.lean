module

public import PaperLib.Algebra.QuantizationMomentumMap.FormalStar
public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra
public import PaperLib.Analysis.LocallyConvex.GateauxFrechetHolomorphy
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Connected.Basic

/-!
# Formal and Strict Holomorphic Star Products in Deformation Quantization

This module connects formal star products over Poisson algebras (`FormalStarSeries`) with analytic /
strict holomorphic deformation quantization over locally convex and topological algebras:

* `DeformationQuantization.IsFormalStarProduct`: formal star product coefficients $(C_n)_{n \ge 0}$
  quantizing a Poisson algebra $(P, \{\cdot, \cdot\})$ via $C_0(f, g) = f g$, unitality of $1$,
  formal associativity, and semiclassical commutator $C_1(f, g) - C_1(g, f) = \{f, g\}$.
* `DeformationQuantization.IsDeformationDomain`: connected nonempty open parameter domains
  $\mathfrak{D} \subseteq \mathbb{C}$ admitting $0$ as a punctured accumulation point (`AccPt 0`),
  including $\mathbb{C}$ itself, open disks $B_r(0)$, and punctured open neighborhoods of $0$.
* `DeformationQuantization.StrictStarProduct`: strict deformation quantizations
  $(\mathcal{A}, \star_\hbar)_{\hbar \in \mathfrak{D}}$ of a topological Poisson
  $\mathbb{C}$-algebra $(\mathcal{A}, \{\cdot, \cdot\})$, requiring continuous associative products
  $\star_\hbar$ with shared unit $1$, locally convex Fréchet holomorphy of
  $\hbar \mapsto f \star_\hbar g$ on $\mathfrak{D}$, classical limit
  $f \star_\hbar g \to f \cdot g$, and TVS $\hbar$-derivative of the commutator tending to
  $i \{f, g\}$ as $\hbar \to 0$ within $\mathfrak{D} \setminus \{0\}$.
* Uniqueness and evaluation at $\hbar = 0 \in \mathfrak{D}$ in Hausdorff topological algebras,
  scalar linearity of $\star_\hbar$, and the canonical classical strict star product witness when
  $\{\cdot, \cdot\} = 0$.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace DeformationQuantization

/-! ### 1. Formal deformation quantization of a Poisson algebra -/

section FormalQuantization

variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]

/-- A formal star product quantizing a Poisson algebra $(P, B)$ consists of star-product
coefficients $c : \mathbb{N} \to P \to_R P \to_R P$ satisfying the semiclassical limit identity
$c_1(f, g) - c_1(g, f) = B(f, g)$ for a Poisson bracket $B$ on $P$. -/
def IsFormalStarProduct (B : P →ₗ[R] P →ₗ[R] P) (c : ℕ → P →ₗ[R] P →ₗ[R] P) : Prop :=
  B.IsPoissonBracket ∧ LinearMap.IsStarProductCoeffs c ∧ ∀ f g : P, c 1 f g - c 1 g f = B f g

theorem isFormalStarProduct_def (B : P →ₗ[R] P →ₗ[R] P) (c : ℕ → P →ₗ[R] P →ₗ[R] P) :
    IsFormalStarProduct B c =
      (B.IsPoissonBracket ∧ LinearMap.IsStarProductCoeffs c ∧
        ∀ f g : P, c 1 f g - c 1 g f = B f g) := by
  rfl

@[simp]
theorem isFormalStarProduct_iff {B : P →ₗ[R] P →ₗ[R] P} {c : ℕ → P →ₗ[R] P →ₗ[R] P} :
    IsFormalStarProduct B c ↔
      B.IsPoissonBracket ∧ LinearMap.IsStarProductCoeffs c ∧
        ∀ f g : P, c 1 f g - c 1 g f = B f g :=
  Iff.rfl

theorem IsFormalStarProduct.isPoissonBracket {B : P →ₗ[R] P →ₗ[R] P}
    {c : ℕ → P →ₗ[R] P →ₗ[R] P} (h : IsFormalStarProduct B c) :
    B.IsPoissonBracket :=
  h.1

theorem IsFormalStarProduct.isStarProductCoeffs {B : P →ₗ[R] P →ₗ[R] P}
    {c : ℕ → P →ₗ[R] P →ₗ[R] P} (h : IsFormalStarProduct B c) :
    LinearMap.IsStarProductCoeffs c :=
  h.2.1

theorem IsFormalStarProduct.classical_limit {B : P →ₗ[R] P →ₗ[R] P}
    {c : ℕ → P →ₗ[R] P →ₗ[R] P} (h : IsFormalStarProduct B c) (f g : P) :
    c 0 f g = f * g :=
  h.2.1.coeff_zero_apply f g

theorem IsFormalStarProduct.semiclassical_limit {B : P →ₗ[R] P →ₗ[R] P}
    {c : ℕ → P →ₗ[R] P →ₗ[R] P} (h : IsFormalStarProduct B c) (f g : P) :
    c 1 f g - c 1 g f = B f g :=
  h.2.2 f g

/-- The intrinsic first-order commutator bracket `FormalStarSeries.starPoissonBracket c` equals the
quantized Poisson bracket $B$. -/
theorem IsFormalStarProduct.starPoissonBracket_eq {B : P →ₗ[R] P →ₗ[R] P}
    {c : ℕ → P →ₗ[R] P →ₗ[R] P} (h : IsFormalStarProduct B c) :
    FormalStarSeries.starPoissonBracket c = B := by
  ext f g
  rw [FormalStarSeries.starPoissonBracket_apply]
  exact h.semiclassical_limit f g

/-- The undeformed classical multiplication coefficients quantize the zero Poisson bracket. -/
theorem isFormalStarProduct_classical_zero :
    IsFormalStarProduct (0 : P →ₗ[R] P →ₗ[R] P) (LinearMap.classicalStarCoeffs R P) := by
  refine ⟨LinearMap.isPoissonBracket_zero,
    LinearMap.isStarProductCoeffs_classicalStarCoeffs R P, fun _ _ ↦ ?_⟩
  simp

end FormalQuantization

/-! ### 2. Complex deformation domains with accumulation point $0$ -/

/-- A subset $\mathfrak{D} \subseteq \mathbb{C}$ is a deformation domain if it is open, nonempty,
connected (`IsPreconnected`), and has $0 \in \mathbb{C}$ as an accumulation point. -/
def IsDeformationDomain (𝔇 : Set ℂ) : Prop :=
  IsOpen 𝔇 ∧ IsPreconnected 𝔇 ∧ 𝔇.Nonempty ∧ AccPt (0 : ℂ) (𝓟 𝔇)

theorem isDeformationDomain_def (𝔇 : Set ℂ) :
    IsDeformationDomain 𝔇 =
      (IsOpen 𝔇 ∧ IsPreconnected 𝔇 ∧ 𝔇.Nonempty ∧ AccPt (0 : ℂ) (𝓟 𝔇)) := by
  rfl

@[simp]
theorem isDeformationDomain_iff {𝔇 : Set ℂ} :
    IsDeformationDomain 𝔇 ↔
      IsOpen 𝔇 ∧ IsPreconnected 𝔇 ∧ 𝔇.Nonempty ∧ AccPt (0 : ℂ) (𝓟 𝔇) :=
  Iff.rfl

theorem IsDeformationDomain.isOpen {𝔇 : Set ℂ} (h𝔇 : IsDeformationDomain 𝔇) : IsOpen 𝔇 :=
  h𝔇.1

theorem IsDeformationDomain.accPt_zero {𝔇 : Set ℂ} (h𝔇 : IsDeformationDomain 𝔇) :
    AccPt (0 : ℂ) (𝓟 𝔇) :=
  h𝔇.2.2.2

/-- For any deformation domain $\mathfrak{D}$, the punctured neighborhood filter
$\mathcal{N}[\mathfrak{D} \setminus \{0\}](0)$ is nontrivial (`NeBot`). -/
theorem IsDeformationDomain.nhdsWithin_diff_zero_neBot {𝔇 : Set ℂ}
    (h𝔇 : IsDeformationDomain 𝔇) :
    NeBot (𝓝[𝔇 \ {0}] (0 : ℂ)) :=
  accPt_principal_iff_nhdsWithin.mp h𝔇.accPt_zero

/-- Every open subset $U \subseteq \mathbb{C}$ containing $0$ admits $0$ as an accumulation
point. -/
theorem accPt_zero_of_isOpen_mem {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) :
    AccPt (0 : ℂ) (𝓟 U) := by
  have hle : 𝓝[≠] (0 : ℂ) ≤ 𝓟 U :=
    le_principal_iff.mpr (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds h0))
  rw [AccPt, inf_of_le_left hle]
  infer_instance

/-- The entire complex plane $\mathbb{C}$ is a deformation domain. -/
theorem isDeformationDomain_univ : IsDeformationDomain (Set.univ : Set ℂ) :=
  ⟨isOpen_univ, isPreconnected_univ, univ_nonempty, accPt_zero_of_isOpen_mem isOpen_univ trivial⟩

/-- Every open disk $B_r(0) \subseteq \mathbb{C}$ of positive radius $r > 0$ is a deformation
domain. -/
theorem isDeformationDomain_ball_zero {r : ℝ} (hr : 0 < r) :
    IsDeformationDomain (Metric.ball (0 : ℂ) r) :=
  ⟨Metric.isOpen_ball, (convex_ball (0 : ℂ) r).isPreconnected,
    ⟨0, Metric.mem_ball_self hr⟩,
    accPt_zero_of_isOpen_mem Metric.isOpen_ball (Metric.mem_ball_self hr)⟩

/-! ### 3. Strict holomorphic star products -/

/-- A **strict (holomorphic) star product** on a topological Poisson $\mathbb{C}$-algebra
$(A, B)$ over a deformation domain $\mathfrak{D} \subseteq \mathbb{C}$ consists of a family of
associative continuous $\mathbb{C}$-bilinear products $\star_\hbar$ ($\hbar \in \mathfrak{D}$)
sharing the classical unit $1$, depending Fréchet holomorphically on $\hbar \in \mathfrak{D}$, and
satisfying the continuous classical and semiclassical limits as $\hbar \to 0$ in
$\mathfrak{D} \setminus \{0\}$. -/
structure StrictStarProduct (A : Type*) [CommRing A] [Algebra ℂ A] [TopologicalSpace A]
    (B : A →ₗ[ℂ] A →ₗ[ℂ] A) (𝔇 : Set ℂ) where
  isPoissonBracket : B.IsPoissonBracket
  continuous_mul_classical : Continuous (fun p : A × A ↦ p.1 * p.2)
  continuous_poisson : Continuous (fun p : A × A ↦ B p.1 p.2)
  isDeformationDomain : IsDeformationDomain 𝔇
  /-- Deformed $\mathbb{C}$-bilinear product $\star_\hbar$ indexed by $\hbar \in \mathbb{C}$. -/
  star : ℂ → A →ₗ[ℂ] A →ₗ[ℂ] A
  star_assoc : ∀ ħ ∈ 𝔇, ∀ f g h : A, star ħ (star ħ f g) h = star ħ f (star ħ g h)
  continuous_star : ∀ ħ ∈ 𝔇, Continuous (fun p : A × A ↦ star ħ p.1 p.2)
  one_star : ∀ ħ ∈ 𝔇, ∀ f : A, star ħ 1 f = f
  star_one : ∀ ħ ∈ 𝔇, ∀ f : A, star ħ f 1 = f
  holomorphic_star : ∀ f g : A,
    LocallyConvex.IsLCFrechetHolomorphicOn (fun ħ : ℂ ↦ star ħ f g) 𝔇
  classical_limit : ∀ f g : A,
    Tendsto (fun ħ : ℂ ↦ star ħ f g) (𝓝[𝔇 \ {0}] 0) (𝓝 (f * g))
  /-- Complex $\hbar$-derivative of the star commutator $f \star_\hbar g - g \star_\hbar f$. -/
  commutatorDeriv : ℂ → A → A → A
  hasTVSDerivAt_commutator : ∀ ħ ∈ 𝔇, ∀ f g : A,
    LocallyConvex.HasTVSDerivAt (fun z : ℂ ↦ star z f g - star z g f) (commutatorDeriv ħ f g) ħ
  semiclassical_limit : ∀ f g : A,
    Tendsto (fun ħ : ℂ ↦ commutatorDeriv ħ f g) (𝓝[𝔇 \ {0}] 0) (𝓝 (Complex.I • B f g))

namespace StrictStarProduct

variable {A : Type*} [CommRing A] [Algebra ℂ A] [TopologicalSpace A]
  {B : A →ₗ[ℂ] A →ₗ[ℂ] A} {𝔇 : Set ℂ}

/-- Scalar multiples of the unit act by scalar multiplication on the left under $\star_\hbar$. -/
theorem algebraMap_star (S : StrictStarProduct A B 𝔇) {ħ : ℂ} (hħ : ħ ∈ 𝔇) (c : ℂ) (f : A) :
    S.star ħ (algebraMap ℂ A c) f = c • f := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, S.one_star ħ hħ f]

/-- Scalar multiples of the unit act by scalar multiplication on the right under $\star_\hbar$. -/
theorem star_algebraMap (S : StrictStarProduct A B 𝔇) {ħ : ℂ} (hħ : ħ ∈ 𝔇) (f : A) (c : ℂ) :
    S.star ħ f (algebraMap ℂ A c) = c • f := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, S.star_one ħ hħ f]

/-- If $0 \in \mathfrak{D}$ and $A$ is Hausdorff, continuity at $0$ and the classical limit force
$f \star_0 g = f \cdot g$. -/
theorem star_zero_eq_mul [T2Space A] (S : StrictStarProduct A B 𝔇) (h0 : (0 : ℂ) ∈ 𝔇)
    (f g : A) :
    S.star 0 f g = f * g := by
  have hcontAt : ContinuousAt (fun ħ : ℂ ↦ S.star ħ f g) 0 :=
    (S.holomorphic_star f g).continuousOn.continuousAt (S.isDeformationDomain.isOpen.mem_nhds h0)
  have htend₀ : Tendsto (fun ħ : ℂ ↦ S.star ħ f g) (𝓝[𝔇 \ {0}] 0) (𝓝 (S.star 0 f g)) :=
    hcontAt.tendsto.mono_left nhdsWithin_le_nhds
  have _ : NeBot (𝓝[𝔇 \ {0}] (0 : ℂ)) := S.isDeformationDomain.nhdsWithin_diff_zero_neBot
  exact tendsto_nhds_unique htend₀ (S.classical_limit f g)

/-- If $A$ is Hausdorff and $\hbar \mapsto \partial_\hbar(f \star_\hbar g - g \star_\hbar f)$ is
continuous within $\mathfrak{D}$ at $0$, then its value at $\hbar = 0$ equals $i \{f, g\}$. -/
theorem commutatorDeriv_zero_eq [T2Space A] (S : StrictStarProduct A B 𝔇)
    {f g : A} (hcont : ContinuousWithinAt (fun ħ : ℂ ↦ S.commutatorDeriv ħ f g) 𝔇 0) :
    S.commutatorDeriv 0 f g = Complex.I • B f g := by
  have htend₀ :
      Tendsto (fun ħ : ℂ ↦ S.commutatorDeriv ħ f g) (𝓝[𝔇 \ {0}] 0)
        (𝓝 (S.commutatorDeriv 0 f g)) :=
    hcont.mono Set.sdiff_subset
  have _ : NeBot (𝓝[𝔇 \ {0}] (0 : ℂ)) := S.isDeformationDomain.nhdsWithin_diff_zero_neBot
  exact tendsto_nhds_unique htend₀ (S.semiclassical_limit f g)

end StrictStarProduct

/-- Canonical undeformed strict star product on any topological commutative $\mathbb{C}$-algebra
quantizing the zero Poisson bracket over the full parameter plane $\mathfrak{D} = \mathbb{C}$. -/
def classicalStrictStarProduct (A : Type*) [CommRing A] [Algebra ℂ A]
    [TopologicalSpace A] [ContinuousMul A] :
    StrictStarProduct A (0 : A →ₗ[ℂ] A →ₗ[ℂ] A) Set.univ where
  isPoissonBracket := LinearMap.isPoissonBracket_zero
  continuous_mul_classical := continuous_mul
  continuous_poisson := continuous_const
  isDeformationDomain := isDeformationDomain_univ
  star _ := LinearMap.mul ℂ A
  star_assoc _ _ f g h := mul_assoc f g h
  continuous_star _ _ := continuous_mul
  one_star _ _ f := one_mul f
  star_one _ _ f := mul_one f
  holomorphic_star f g := LocallyConvex.isLCFrechetHolomorphicOn_const isOpen_univ (f * g)
  classical_limit f g := tendsto_const_nhds
  commutatorDeriv _ _ _ := 0
  hasTVSDerivAt_commutator ħ _ f g := by
    have hzero :
        (fun _ : ℂ ↦ LinearMap.mul ℂ A f g - LinearMap.mul ℂ A g f) = fun _ : ℂ ↦ (0 : A) := by
      ext _
      simp [mul_comm]
    rw [hzero]
    exact LocallyConvex.hasTVSDerivAt_const 0 ħ
  semiclassical_limit _ _ := by
    simpa using (tendsto_const_nhds (x := (0 : A)))

@[simp]
theorem classicalStrictStarProduct_star_apply {A : Type*} [CommRing A] [Algebra ℂ A]
    [TopologicalSpace A] [ContinuousMul A] (ħ : ℂ) (f g : A) :
    (classicalStrictStarProduct A).star ħ f g = f * g := by
  rfl

end DeformationQuantization
